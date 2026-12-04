using Intval2Lean, LinearAlgebra, SparseArrays

# The same script can be run with --project pointing to either release.
output_dir = only(ARGS)
mkpath(output_dir)
n = 16_384
diagonal = Diagonal(fill((2,3), n))
bidiagonal = spdiagm(0=>ones(Int,n), 1=>fill(-2,n-1))
tiled = TiledMatrix([(-2,3) (1,4); (2,3) (-1,2)], 128, 128)
rows = size(tiled,1)
left = [mod(3i+j,9)-4 for i in 1:12,j in 1:16]
right = [mod(i+2j,7)-3 for i in 1:16,j in 1:10]
product = left*right

cases = (
    "diagonal2" => ()->opnorm_proof(diagonal,(2,3)),
    "band2" => ()->opnorm_proof(bidiagonal,(2,3)),
    "bandfro" => ()->norm_proof(bidiagonal,(286,287)),
    "tile1" => ()->norm_proof(tiled,(3*rows^2÷4,3*rows^2);p=1),
    "tight2" => ()->opnorm_proof([3 1;0 2],(81//25,327//100)),
    "denseprod" => ()->product_proof(left,right,product),
)
for (label,make_proof) in cases
    proof = make_proof()
    write_lean(joinpath(output_dir,label*".lean"),proof)
    println(label," ",sizeof(proof.source)," ",proof_info(proof).named_subproofs)
end
