using Intval2Lean
using SparseArrays
using LinearAlgebra

n = 10_000

# This externally computed sparse product is an ordinary Julia SparseMatrixCSC.
a = spdiagm(0 => fill(2,n), 1 => fill(-1,n-1))
b = spdiagm(0 => ones(Int,n), -1 => fill(3,n-1))
product = product_proof(a,b,a*b;name="SparseProduct")

# Every occurrence of an interval may take a different value.
interval_matrix = sparse_bounds(n,n,Iterators.flatten((
    ((i,i,(2,3)) for i in 1:n),
    ((i,i+1,(-1//4,1//4)) for i in 1:n-1))))
ranges = fill((7//4,13//4),n)
spectrum = eigen_proof(interval_matrix,ranges;name="RowEnclosures")

# A dense output is stored as a background and diagonal replacements.
identity = Diagonal(ones(Int,n))
divisor = sparse_bounds(n,n,Iterators.flatten((
    ((i,i,1) for i in 1:n),
    ((i,i+1,(-1//256,1//256)) for i in 1:n-1))))
radius = 1//100
quotient = background_bounds(n,n,(-radius,radius),((i,i,(1-radius,1+radius)) for i in 1:n))
witness = ResidualCertificate(identity,identity,radius)
division = quotient_proof(identity,divisor,quotient;certificate=witness,name="VerifiedInverse")

proofs = [product,spectrum,division]
foreach(p -> println(proof_info(p)),proofs)
verify(proofs)
isempty(ARGS) || write_lean(only(ARGS),proofs)
