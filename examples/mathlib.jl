using Intval2Lean
using LinearAlgebra: Diagonal

# Compile the generated module, then typecheck a separate Mathlib client against its exports.
A = Diagonal([3,4])
proofs = [
    norm_proof(A, 5; name="Frobenius"),
    opnorm_proof(A, 4; name="Spectral"),
    determinant_proof(A, 12; name="Determinant"),
    eigen_proof([0 -1; 1 0], ComplexBox((-1,1),(-1,1)); name="Eigenvalues")
]
project = dirname(@__DIR__)
lakepath = chomp(read(Cmd(`lake env printenv LEAN_PATH`; dir=project), String))
lean = chomp(read(Cmd(`lake env which lean`; dir=project), String))
mktempdir() do dir
    src = write_lean(joinpath(dir,"ExternalCertificates.lean"), proofs)
    client = cp(joinpath(@__DIR__,"MathlibClient.lean"),joinpath(dir,"MathlibClient.lean"))
    envpath = string(dir, Sys.iswindows() ? ';' : ':', lakepath)
    run(addenv(Cmd(`$lean -DwarningAsError=true -o ExternalCertificates.olean $src`; dir), "LEAN_PATH"=>envpath))
    run(addenv(Cmd(`$lean -DwarningAsError=true $client`; dir), "LEAN_PATH"=>envpath))
end
