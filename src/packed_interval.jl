# Endpoints are read twice. The first pass chooses exact integer grids and digit
# bounds. The second writes one literal per endpoint row, without storing a cube
# of scalar products. The submitted enclosure is never widened.
packed_endpoints(x::Integer) = (x,x)
packed_endpoints(x::Tuple{Integer,Integer}) = x
function packed_endpoints(x)
    b = asbounds(x)
    b.lo, b.hi
end

function packed_grid(A)
    scale, magnitude = big(1), zero(Q)
    for entry in A
        l, h = packed_endpoints(entry)
        l <= h || throw(ArgumentError("unordered interval endpoints"))
        scale = lcm(scale, denominator(l), denominator(h))
        magnitude = max(magnitude, -Q(l), Q(h))
    end
    scale, magnitude
end

function packed_grid(A::AbstractMatrix{T}) where {T<:Union{Integer,Tuple{Integer,Integer}}}
    lmin, hmax = packed_endpoints(first(A))
    for v in A
        l, h = packed_endpoints(v)
        l <= h || throw(ArgumentError("unordered interval endpoints"))
        lmin, hmax = min(lmin,l), max(hmax,h)
    end
    big(1), max(-big(lmin),big(hmax))
end

# The source literal uses narrow unsigned fields, with the cap as an offset.
# Hex concatenation avoids repeatedly shifting an ever-growing accumulator.
function endpoint_row(A, i, scale, cap, digits, score_digits, profile)
    lo, hi = IOBuffer(), IOBuffer()
    slo, shi = IOBuffer(), IOBuffer()
    nlo, nhi = IOBuffer(), IOBuffer()
    for j in reverse(axes(A,2))
        l, h = packed_endpoints(A[i,j])
        for (v, buf, wide, neg) in ((l,lo,slo,nlo),(h,hi,shi,nhi))
            z = numerator(v)*div(scale,denominator(v)) + cap
            s = string(z; base=16, pad=digits)
            print(buf,s)
            if score_digits > 0
                print(wide,lpad(s,score_digits,'0'))
                profile && print(neg,string(min(z,cap);base=16,pad=score_digits))
            end
        end
    end
    narrow = (String(take!(lo)),String(take!(hi)))
    scores = score_digits == 0 ? nothing : (parse(BigInt,String(take!(slo));base=16),
                                            parse(BigInt,String(take!(shi));base=16))
    negative = profile ? (parse(BigInt,String(take!(nlo));base=16),parse(BigInt,String(take!(nhi));base=16)) : nothing
    narrow, scores, negative
end

struct PackedOutput <: AbstractMatrix{Bounds}
    data::Vector{Tuple{String,String}}
    cols::Int
    digits::Int
    offset::BigInt
    scale::BigInt
end
Base.size(A::PackedOutput) = (length(A.data), A.cols)
function Base.getindex(A::PackedOutput,i::Int,j::Int)
    @boundscheck checkbounds(A,i,j)
    first = (A.cols-j)*A.digits + 1
    segment = first:first+A.digits-1
    l, h = map(s -> parse(BigInt,SubString(s,segment);base=16)-A.offset,A.data[i])
    Bounds(l//A.scale,h//A.scale)
end

function lean_hex(x::Integer)
    s = "0x"*string(abs(x);base=16)
    x < 0 ? "(-"*s*")" : s
end

function emit_endpoint_row(io, name, A, i, scale, cap, digits, wide, ones, ty; profile=false)
    vals, scores, negative = endpoint_row(A,i,scale,cap,digits,wide,profile)
    l,h = vals
    data = "unpack $(size(A,2)) $(4digits) $(lean_hex(cap)) 0x$l 0x$h"
    checked = "by decide +kernel"
    row = "⟨⟨$data, unpack_length ..⟩, $checked⟩"
    if scores !== nothing
        sl, sh = scores
        offset = cap*ones
        row = "⟨$row, ($(lean_hex(sl-offset)), $(lean_hex(sh-offset))), $checked⟩"
    end
    if negative !== nothing
        nl, nh = negative
        row = "⟨$row, ($(lean_hex(nl-cap*ones)), $(lean_hex(nh-cap*ones))), $checked⟩"
    end
    println(io,"private def $name : $ty := $row")
    vals
end

function packed_parameters(A,B,C)
    m,n = size(A)
    p = size(B,2)
    min(m,n,p)>0 || throw(ArgumentError("positive dimensions required"))
    Base.require_one_based_indexing(A,B,C)
    size(B,1)==n && size(C)==(m,p) || throw(DimensionMismatch("matrix product shape"))
    da, ma = packed_grid(A)
    db, mb = packed_grid(B)
    dc, mc = packed_grid(C)
    da *= div(dc,gcd(dc,da*db))  # The product grid must also contain the submitted result.
    a,d,c = numerator(ma*da), numerator(mb*db), numerator(mc*da*db)
    M = max(n*a*d,c)
    # A guard bit and enough payload for [-M,M] shifted to [0,2M].
    wide = cld(ndigits(2M;base=2)+1,4)
    w = 4wide-1
    base = big(1) << (w+1)
    ones = div(base^p-1,base-1)
    (;m,n,p,da,db,a,d,c,M,wide,w,ones)
end

packed_digits(cap) = cld(ndigits(2cap;base=2),4)

function emit_config(io, parameters; visibility="private ")
    (;n,p,a,d,c,M,w,ones) = parameters
    println(io,"$(visibility)def cfg : Config $n $p := ⟨$w, $(lean_hex(a)), $(lean_hex(d)), $(lean_hex(c)), $(lean_hex(M)), $(lean_hex(ones)),")
    println(io,"  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩")
end

function emit_right(io, B, k, t)
    (;p,db,d,wide,ones) = t
    emit_endpoint_row(io,"r$k",B,k,db,d,packed_digits(d),wide,ones,"RightRow $p cfg.d cfg.base";profile=true)
end

function emit_pair(io,A,C,i,t)
    (;n,p,da,db,a,c,wide,ones) = t
    emit_endpoint_row(io,"a$i",A,i,da,a,packed_digits(a),0,ones,"InputRow $n cfg.a")
    vals = emit_endpoint_row(io,"c$i",C,i,da*db,c,packed_digits(c),wide,ones,"ScoredRow $p cfg.c cfg.base")
    println(io,"private def pair$i : CheckedRow cfg right := ⟨a$i, c$i, by decide +kernel⟩")
    vals
end

function packed_conclusion(io,da,db)
    println(io,"def inputA := leftBoxes rows $da\ndef inputB := rightBoxes right $db\ndef output := outputBoxes rows $da $db")
    println(io,"theorem inputA_valid : Valid inputA := left_valid rows $da\ntheorem inputB_valid : Valid inputB := right_valid right $db")
    println(io,"theorem result (X : Family inputA) (Y : Family inputB) : Encloses output (X.val * Y.val) :=")
    println(io,"  enclosed cfg right rows (by decide +kernel) (by decide +kernel) X Y")
end

function packed_header(io,name,imports,depth)
    for mod in imports
        println(io,"import ",mod)
    end
    println(io,"\nnamespace Intval2Lean.Generated.Case_$name")
    println(io,"open Intval2Lean.RadixProduct (Rows)\nopen Intval2Lean.PackedInterval")
    println(io,"set_option maxRecDepth ", max(1024, 4depth+256))
end

function packed_interval_product(A,B,C,name)
    t = packed_parameters(A,B,C)
    (;m,n,p,da,db,c) = t
    io = IOBuffer()
    packed_header(io,name,["Intval2Lean.PackedInterval"],max(m,n,p))
    emit_config(io,t)
    for k in 1:n
        emit_right(io,B,k,t)
    end
    println(io,"private def right : Rows $n (RightRow $p cfg.d cfg.base) := ⟨[",join(("r$k" for k in 1:n),","),"],rfl⟩")
    output_rows = [emit_pair(io,A,C,i,t) for i in 1:m]
    println(io,"private def rows : Rows $m (CheckedRow cfg right) := ⟨[",join(("pair$i" for i in 1:m),","),"],rfl⟩")
    packed_conclusion(io,da,db)
    finish_artifact(io,:mul,PackedOutput(output_rows,p,packed_digits(c),c,da*db),name)
end

"""Lean source modules in dependency order for one dense interval product."""
struct ProductFiles
    directory::String
    modules::Vector{String}
end

# Keep both the depth of the final list expression and the size of each literal bounded.
function join_row_groups(names)
    length(names)==1 && return only(names)
    k = length(names)÷2
    "(appendRows "*join_row_groups(view(names,1:k))*" "*join_row_groups(view(names,k+1:length(names)))*")"
end

"""Write a row-sharded certificate to a new directory. All rows refer to the same exact right factor."""
function write_packed_product(directory::AbstractString,A::AbstractMatrix,B::AbstractMatrix,C::AbstractMatrix;
                              name="PackedProduct",rows_per_module::Int=32)
    checked_name(name)
    rows_per_module > 0 || throw(ArgumentError("rows_per_module must be positive"))
    t = packed_parameters(A,B,C)
    (;m,n,p,da,db) = t
    dest = abspath(directory)
    ispath(dest) && throw(ArgumentError("output directory already exists: $dest"))
    mkpath(dirname(dest))
    modules = String[]
    mktempdir(dirname(dest)) do tmp
        prefix = "Intval2LeanCase_"*name
        function emit(body, label, imports)
            mod = prefix*label
            open(joinpath(tmp,mod*".lean"),"w") do io
                packed_header(io,name,imports,max(m,n,p))
                body(io)
                println(io,"end Intval2Lean.Generated.Case_$name")
            end
            push!(modules,mod)
            mod
        end
        cfg = emit("Config",["Intval2Lean.PackedInterval"]) do io
            emit_config(io,t; visibility="")
        end
        function groups(emit_row,count,parent,label,item,ty)
            chunks, refs = String[],String[]
            for (g,ix) in enumerate(Iterators.partition(1:count,rows_per_module))
                ref = label*string(g)
                push!(refs,ref)
                mod = emit(ref,[parent]) do io
                    for i in ix
                        emit_row(io,i)
                    end
                    println(io,"def $ref : Rows $(length(ix)) ($ty) := ⟨[",join((item*string(i) for i in ix),","),"],rfl⟩")
                end
                push!(chunks,mod)
            end
            chunks,join_row_groups(refs)
        end
        rights, rt = groups((io,k)->emit_right(io,B,k,t),n,cfg,"RightGroup","r","RightRow $p cfg.d cfg.base")
        right = emit("Right",rights) do io
            println(io,"def right : Rows $n (RightRow $p cfg.d cfg.base) := $rt")
        end
        pairs, lt = groups((io,i)->emit_pair(io,A,C,i,t),m,right,"RowGroup","pair","CheckedRow cfg right")
        emit("",pairs) do io
            println(io,"private def rows : Rows $m (CheckedRow cfg right) := $lt")
            packed_conclusion(io,da,db)
            println(io,"#intval2lean_check result\n#print axioms result")
        end
        mv(tmp,dest)
    end
    ProductFiles(dest,modules)
end

"""Compile every certificate module from source, then check the assembled product theorem."""
function verify(f::ProductFiles; lake="lake",project=dirname(@__DIR__))
    mktempdir() do compiled
        # Resolve the pinned toolchain once. Put freshly built certificate modules
        # first, including when a previous bundle used the same module names.
        env = Dict{String,String}()
        for line in eachline(IOBuffer(read(Cmd(`$lake env`;dir=project),String)))
            key, value = split(line,'=';limit=2)
            env[key] = value
        end
        delim = Sys.iswindows() ? ";" : ":"
        env["LEAN_PATH"] = compiled*delim*env["LEAN_PATH"]
        lean = env["LEAN"]
        for mod in f.modules
            src = joinpath(f.directory,mod*".lean")
            obj = joinpath(compiled,mod*".olean")
            cmd = `$lean -DwarningAsError=true -R $(f.directory) -o $obj $src`
            proc = run(ignorestatus(addenv(Cmd(cmd;dir=project),env)))
            success(proc) || error("Lean rejected certificate module $mod (exit $(proc.exitcode))")
        end
    end
    true
end
