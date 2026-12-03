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
eigen_proof(a,result;isolate=false,kw...)=formalize(isolate ? :eigpair : :eigen,a;result,kw...)

"""Size and representation of an artifact, available before kernel replay."""
function proof_info(p::Formalization)
    header=first(split(p.source,'\n';limit=2))
    (operation=p.operation, result_size=p.result isa Bounds ? () : size(p.result), checker=split(header,'.')[end],
     source_bytes=sizeof(p.source), named_subproofs=count("private theorem ",p.source))
end

function literal_endpoint(x)
    x isa Integer && return Q(x)
    x isa AbstractString || throw(ArgumentError("use an integer or a quoted rational endpoint"))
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

"""Read an external enclosure claim from TOML and construct its Lean proof source."""
function read_claim(path::AbstractString)
    d=TOML.parsefile(path)
    op=Symbol(d["operation"])
    backend=Symbol(get(d,"backend","auto"))
    name=get(d,"name",string(op))
    a=read_matrix(d["A"])
    if op in (:eigen,:eigpair)
        if op===:eigen && d["result"]["format"]=="interval"
            return eigen_proof(a,literal_box(d["result"]["value"]);backend,name)
        end
        d["result"]["format"]=="ranges" || throw(ArgumentError("expected ranges"))
        return formalize(op,a;result=literal_box.(d["result"]["values"]),backend,name)
    end
    cert=if haskey(d,"certificate")
        c=d["certificate"]
        op===:rdiv || throw(ArgumentError("the TOML certificate format is for right division"))
        ResidualCertificate(read_matrix(c["preconditioner"]),read_matrix(c["center"]),literal_endpoint(c["radius"]))
    end
    formalize(op,a,read_matrix(d["B"]);result=read_matrix(d["result"]),certificate=cert,backend,name)
end
