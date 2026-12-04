"""A scoped Lean worker. Each request starts from the same checked imports and
an empty set of local certificate declarations. Use with_verifier to manage its lifetime."""
mutable struct VerificationSession
    directory::String
    project::String
    lake::String
    imports::String
    worker::Union{Nothing,Base.Process}
    lock::ReentrantLock
    closed::Bool
end

function stop_worker!(s)
    p = s.worker
    isnothing(p) && return
    s.worker = nothing
    # EOF ends the worker even if the previous verification failed.
    close(p.in)
    try
        wait(p)
    finally
        close(p.out)
    end
end

"""Reuse Lean imports for consecutive certificates with the same import header.
The do-block closes its process and temporary files, including after an exception."""
function with_verifier(f; lake="lake",project=dirname(@__DIR__))
    mktempdir() do d
        s = VerificationSession(d,abspath(project),lake,"",nothing,ReentrantLock(),false)
        try
            f(s)
        finally
            lock(s.lock) do
                s.closed = true
                stop_worker!(s)
            end
        end
    end
end

function verify(s::VerificationSession,p::Formalization)
    lock(s.lock) do
        s.closed && throw(ArgumentError("verification session has closed"))
        start = findfirst(r"(?m)^namespace (Intval2Lean\.Generated\.Case_[A-Za-z][A-Za-z0-9_]*)\s*$",p.source)
        isnothing(start) && throw(ArgumentError("expected a generated certificate namespace"))
        imports = strip(SubString(p.source,1,first(start)-1))
        all(l -> isempty(l) || occursin(r"^import [A-Za-z0-9_.]+$",l),split(imports,'\n')) ||
            throw(ArgumentError("invalid certificate import header"))
        path = joinpath(s.directory,"Certificate.lean")
        write_lean(path,p)
        if isnothing(s.worker) || imports != s.imports
            stop_worker!(s)
            write(joinpath(s.directory,"Imports.lean"),imports,"\n")
            worker = joinpath(s.directory,"Worker.lean")
            write(worker,imports,"\nimport Intval2Lean.Session\n#intval2lean_session\ndef main := Intval2Lean.Session.run\n")
            cmd = `$(s.lake) env lean -DwarningAsError=true --run $worker $(s.directory)`
            s.worker = open(Cmd(cmd;dir=s.project),"r+")
            s.imports = imports
        end
        w = s.worker
        println(w,"check")
        flush(w)
        response = readline(w)
        response=="accepted" && return true
        response=="rejected" && error("Lean rejected the certificate")
        stop_worker!(s)
        error("Lean verification worker exited without a verdict: $response")
    end
end
