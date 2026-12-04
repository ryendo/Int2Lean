using SparseArrays
@testset "precomputed product and norm certificates" begin
    X=[(-1)^i * (2i-j)//6 for i in 1:5,j in 1:8]
    Y=[(j-2i)//15 for i in 1:8,j in 1:7]
    Z=X*Y
    p=product_proof(X,Y,Z)
    @test proof_info(p).checker=="RadixProduct"
    @test p.result==Intval2Lean.boxmatrix(Z)
    # Repeated entries, holes on two offsets, a rectangular shape and implicit zeros.
    b=sparse_bounds(5,7,[(1,1,(-2,-1)),(3,3,(1,3)),(1,3,1),(4,6,-1)])
    band=opnorm_proof(b,(1,4))
    @test proof_info(band).checker=="BandNorm"
    emptyband=opnorm_proof(spzeros(Int,3,4),0)
    f=norm_proof(b,(1,4))
    @test proof_info(f).checker=="BlockSum"
    T=repeat([1 -2 1 3],33,8)
    Ybig=reshape([(-1)^i for i in 1:32],32,1)
    rowcert=product_proof(T,Ybig,T*Ybig)
    @test proof_info(rowcert).checker=="RadixRows"
    @test verify([p,band,emptyband,f,rowcert])
    wrong=copy(Z); wrong[3,4]+=1
    @test_throws ProcessFailedException verify(product_proof(X,Y,wrong))
    # At base 1 the wrong answer digits [-1,1] cancel. Its packed identity
    # holds, but the proof of digit uniqueness must reject that base.
    collision=product_proof(zeros(Int,1,1),zeros(Int,1,2),[-1 1];backend=:radix)
    forged=replace(collision.source,"scores 2 0 0 1"=>"scores 1 0 0 1")
    @test forged!=collision.source
    @test_throws ProcessFailedException verify(Formalization(:mul,collision.result,forged))
    @test_throws ProofWitnessUnavailable product_proof(fill((1,2),1,1),ones(Int,1,1),fill(2,1,1);backend=:radix)
end
