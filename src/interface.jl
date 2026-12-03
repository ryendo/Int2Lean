"""Create a canonical CSC matrix of closed intervals from one-based (row, column, value) triples."""
function sparse_bounds(m::Integer,n::Integer,entries)
    m>0 && n>0 || throw(ArgumentError("matrix dimensions must be positive"))
    ii,jj,values=Int[],Int[],Bounds[]
    seen=Set{Tuple{Int,Int}}()
    for (i,j,v) in entries
        i isa Integer && j isa Integer && 1<=i<=m && 1<=j<=n || throw(ArgumentError("entry outside matrix dimensions"))
        (i,j) in seen && throw(ArgumentError("duplicate coordinate ($i,$j)"))
        push!(seen,(i,j))
        x=asbounds(v)
        if !iszero(x)
            push!(ii,i); push!(jj,j); push!(values,x)
        end
    end
    sparse(ii,jj,values,Int(m),Int(n))
end

"""Construct a proof of a supplied entrywise sum enclosure."""
sum_proof(a,b,result;kw...)=formalize(:add,a,b;result,kw...)
"""Construct a proof of a supplied entrywise difference enclosure."""
difference_proof(a,b,result;kw...)=formalize(:sub,a,b;result,kw...)
"""Construct a proof of a supplied matrix product enclosure."""
product_proof(a,b,result;kw...)=formalize(:mul,a,b;result,kw...)
"""Construct a proof of regularity and a supplied right quotient enclosure."""
quotient_proof(a,b,result;kw...)=formalize(:rdiv,a,b;result,kw...)
"""Construct a proof of a supplied real spectral enclosure or a pair of isolated roots."""
function eigen_proof(a,result;isolate=false,index=nothing,kw...)
    isnothing(index) && return formalize(isolate ? :eigpair : :eigen,a;result,kw...)
    isolate && throw(ArgumentError("choose either a numbered eigenvalue or pair isolation"))
    indexed_eigen_proof(a,index,result;kw...)
end

"""Size and representation of an artifact, available before kernel replay."""
function proof_info(p::Formalization)
    header=first(split(p.source,'\n';limit=2))
    (operation=p.operation, result_size=p.result isa AbstractArray ? size(p.result) : (), checker=split(header,'.')[end],
     source_bytes=sizeof(p.source), named_subproofs=count("private theorem ",p.source))
end

function literal_endpoint(x)
    x isa Integer && return Q(x)
    x isa AbstractString || throw(ArgumentError("use an integer, quoted rational, or quoted f64 bit pattern"))
    if startswith(x,"f64:")
        occursin(r"\Af64:[0-9a-fA-F]{16}\z",x) ||
            throw(ArgumentError("expected 16 hexadecimal digits after f64:"))
        value=reinterpret(Float64,parse(UInt64,x[5:end];base=16))
        isfinite(value) || throw(ArgumentError("expected a finite binary64 endpoint"))
        return Q(value)
    end
    t=split(x,'/';keepempty=true)
    1<=length(t)<=2 && all(s->occursin(r"\A[+-]?[0-9]+\z",s),t) ||
        throw(ArgumentError("invalid rational literal $x"))
    denominator=length(t)==2 ? parse(BigInt,t[2]) : big(1)
    denominator>0 || throw(ArgumentError("denominator must be positive"))
    parse(BigInt,t[1])//denominator
end
function literal_box(x)
    if x isa AbstractVector
        length(x)==2 || throw(ArgumentError("expected two endpoints"))
        return Bounds(literal_endpoint(x[1]),literal_endpoint(x[2]))
    end
    t=literal_endpoint(x)
    Bounds(t,t)
end

function read_matrix(table)
    format=table["format"]
    if format=="uniform"
        UniformMatrix(table["rows"],table["cols"],literal_box(table["value"]))
    elseif format=="tiled"
        TiledMatrix(read_matrix(table["tile"]),table["row_copies"],table["col_copies"])
    elseif format=="sparse"
        sparse_bounds(table["rows"],table["cols"],((e[1],e[2],literal_box(e[3])) for e in table["entries"]))
    elseif format=="background"
        background_bounds(table["rows"],table["cols"],literal_box(table["default"]),
                          ((e[1],e[2],literal_box(e[3])) for e in table["entries"]))
    elseif format=="symmetric_tridiagonal"
        diagonal=literal_box.(table["diagonal"])
        edges=literal_box.(table["offdiagonal"])
        length(edges)+1==length(diagonal) || throw(DimensionMismatch("expected n-1 off-diagonal entries"))
        LinearAlgebra.SymTridiagonal(diagonal,edges)
    elseif format=="diagonal"
        Diagonal(literal_box.(table["values"]))
    elseif format=="dense"
        rows=table["values"]
        !isempty(rows) && !isempty(first(rows)) && all(r->length(r)==length(first(rows)),rows) ||
            throw(ArgumentError("dense rows must be rectangular and nonempty"))
        [literal_box(rows[i][j]) for i in eachindex(rows), j in eachindex(first(rows))]
    else
        throw(ArgumentError("unsupported matrix format $format"))
    end
end

function read_value(t)
    fmt=t["format"]
    if fmt=="interval"
        return literal_box(t["value"])
    elseif fmt in ("vector","ranges")
        return literal_box.(t["values"])
    elseif fmt=="complex"
        return ComplexBox(literal_box(t["real"]),literal_box(t["imag"]))
    elseif fmt=="boolean"
        t["value"] isa Bool || throw(ArgumentError("expected a Boolean value"))
        return t["value"]
    elseif fmt=="empty"
        return nothing
    end
    read_matrix(t)
end

function read_domain(d)
    vars=Tuple(Symbol.(d["variables"]))
    vals=literal_box.(d["bounds"])
    length(unique(vars))==length(vars)==length(vals) && !isempty(vars) ||
        throw(ArgumentError("supply one box per distinct variable"))
    NamedTuple{vars}(Tuple(vals))
end

"""Read a data-only TOML claim from a file or stream. Endpoints support integers,
quoted rationals, and exact binary64 bit patterns such as `"f64:3fb999999999999a"`."""
read_claim(path::AbstractString)=formalize_claim(TOML.parsefile(path))
read_claim(io::IO)=formalize_claim(TOML.parse(io))

function formalize_claim(d)
    op=Symbol(d["operation"]); op in operations() || throw(ArgumentError("unknown operation $op"))
    result=read_value(d["result"])
    opts=Dict{Symbol,Any}(:name=>get(d,"name",string(op)))
    for k in ("depth","power","partitions","index")
        haskey(d,k) && (opts[Symbol(k)]=d[k])
    end
    for k in ("backend","wrt","variable","method")
        haskey(d,k) && (opts[Symbol(k)]=Symbol(d[k]))
    end
    if haskey(d,"p")
        opts[:p]=d["p"]=="Inf" ? Inf : d["p"]=="fro" ? :fro : d["p"]
    end
    for k in ("normA","normInv")
        haskey(d,k) && (opts[Symbol(k)]=literal_box(d[k]))
    end
    haskey(d,"margin") && (opts[:margin]=literal_endpoint(d["margin"]))
    haskey(d,"direction") && (opts[:vector]=literal_endpoint.(d["direction"]))
    if haskey(d,"certificate")
        c=d["certificate"]
        op in (:rdiv,:solve,:inverse,:cond) || throw(ArgumentError("unexpected residual certificate"))
        opts[:certificate]=ResidualCertificate(read_matrix(c["preconditioner"]),read_matrix(c["center"]),literal_endpoint(c["radius"]))
    end
    if op in (:expression,:derivative,:gradient,:jacobian)
        expr=op===:jacobian ? Meta.parse.(d["formulas"]) : Meta.parse(d["formula"])
        return formalize(op,expr,read_domain(d["domain"]);result,opts...)
    elseif op===:root
        return formalize(op,Meta.parse(d["formula"]);result,opts...)
    elseif op===:integral
        return formalize(op,Meta.parse(d["formula"]),read_value(d["A"]);result,opts...)
    end
    args=[read_value(d[key]) for key in ("A","B") if haskey(d,key)]
    formalize(op,args...;result,opts...)
end
