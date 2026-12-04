using Intval2Lean, LinearAlgebra

# The caller supplies the index and both endpoints. Two eigenvalues equal 2.
cluster = eigen_proof(Diagonal([4,2,2]), (2,2); index=2)

# A and B do not commute. Certify the middle eigenvalue of A*x = λ*B*x.
pencil = read_claim(joinpath(@__DIR__, "indexed-eigen.toml"))

# Every real diagonal in these boxes is allowed. No sorting of input rows is needed.
n = 16_384
A = Diagonal(vcat(fill((6,7), n÷2), fill((2,3), n÷2)))
B = Diagonal(fill((1,2), n))
large = indexed_eigen_proof(A, n÷2, (1,3); mass=B)
# Adjacent rows also interact in this pencil. Their coupling changes the enclosure.
coupled = SymTridiagonal(vcat(fill(8,n÷2),fill(2,n÷2)),ones(Int,n-1))
tridiagonal = indexed_eigen_proof(coupled, n÷2, (0,2); mass=Diagonal(fill(2,n)))
verify([cluster, pencil, large, tridiagonal])

# Enclose an interior eigenvalue while every adjacent coupling is nonzero.
# The diagonal and each edge may vary independently inside their input boxes.
diagvals = vcat(fill(Bounds(1,11//10),8191),[Bounds(3,3)],fill(Bounds(5,51//10),8192))
edges = fill(Bounds(1//2_000_000,1//1_000_000), n-1)
isolated = indexed_eigen_proof(SymTridiagonal(diagvals,edges),8192,
    (1499999//1000000,1500001//1000000);mass=Diagonal(fill(2,n)))
verify(isolated)
