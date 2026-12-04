# Intval2Lean

Intval2Lean turns numerical enclosures from INTLAB, kv, IntervalArithmetic.jl and other libraries into Lean 4 theorems about Mathlib objects. The caller supplies the inputs, the operation and the proposed result. Julia constructs a proof. Lean independently checks it against the exact input and output bounds.

[Operation reference](docs/operations.md) · [Worked examples and benchmarks](docs/guide.md) · [Slides (PDF)](docs/slides/intval2lean.pdf)

## Verify an interval matrix product

Let $x\in[1,2]$ and $y\in[3,4]$. Multiplying the two matrices gives

```math
A=\begin{pmatrix}x&1\\2&y\end{pmatrix},\qquad
B=\begin{pmatrix}1&1\\1&2\end{pmatrix},\qquad
AB=\begin{pmatrix}x+1&x+2\\2+y&2+2y\end{pmatrix}.
```

For every such $x,y$, each entry of $AB$ lies in the corresponding interval below. For example, the top-left entry is $x+1\in[2,3]$. The bottom-right entry is $2+2y\in[8,10]$ and reaches 10 when $y=4$.

```math
C=\begin{pmatrix}
{[2,3]} & {[3,4]} \\
{[5,6]} & {[8,10]}
\end{pmatrix}.
```

In Julia, ordinary interval matrix multiplication produces the candidate $C$.

```julia
using IntervalArithmetic, Intval2Lean

A = [interval(1, 2) interval(1)
     interval(2)    interval(3, 4)]
B = interval.([1 1; 1 2])
answer = A * B                         # computed by IntervalArithmetic.jl
p = product_proof(A, B, answer; name="SquareProduct")

verify(p)                              # returns true after Lean checks the proof
write_lean("SquareProduct.lean", p)
```

For any interval matrix `P`, `Family P` represents the real matrices whose entries belong to the corresponding intervals of `P`. Thus `result` below quantifies over every admissible pair of input matrices. The proof checks bounds on the two terms of each dot product, then checks that their sum lies in the declared output interval. [Complete generated proof](examples/SquareProduct.lean) · [Product lemma](Intval2Lean/Matrix.lean)

```lean
def output : Boxes 2 2 :=
  ![![⟨2, 3⟩, ⟨3, 4⟩], ![⟨5, 6⟩, ⟨8, 10⟩]]
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val * B.val) :=
  enclosed_mul termBounds (by decide +kernel) A B
#intval2lean_check result
#print axioms result
```

## Scope and verification

- **Matrix and scalar operations.** Check sums, products, right quotients, norms, determinants, interval functions and more. For a right quotient, the proof also establishes invertibility of every admissible divisor. [Operation signatures and hypotheses](docs/operations.md)
- **Numbered eigenvalues.** For a real symmetric pencil $Av=\lambda Bv$, the certificate proves $B\succ0$ and encloses the requested eigenvalue in ascending order, counting multiplicity. For the ordinary problem take $B=I$. The guarantee covers every symmetric pair in the input boxes. [Worked three-dimensional pencil](docs/guide.md#certify-an-eigenvalue-by-number)
- **Exact inputs.** Finite binary64 endpoints denote their exact stored rational values. External libraries may propose bounds and witnesses using floating-point arithmetic. Lean checks the resulting proof, and the axiom audit permits only `propext`, `Classical.choice` and `Quot.sound`. A failed check leaves the claim unproved. [Verification details](docs/guide.md#how-verification-works)
- **Large matrices.** Repeated blocks can share a single subproof. In one v0.4 run on a structured tridiagonal pencil of order 50,000, Julia generated the certificate in 2.510 s and Lean verified $\lambda_{25000}\in[1.499999,1.500001]$ in 2.835 s with prebuilt dependencies. [Matrix family, hardware and benchmark command](docs/guide.md#version-04-replay-measurements)

## Getting started

Install Julia 1.10 or later in the 1.x series and [Elan](https://github.com/leanprover/elan). The repository pins Lean, Mathlib and LeanCert.

```sh
gh repo clone ryendo/Intval2Lean
cd Intval2Lean
julia --project=. -e 'using Pkg; Pkg.instantiate()'
lake exe cache get
lake build
```

Check the [same square product from TOML](examples/square-product.toml) and save its proof. The successful run prints the theorem's axiom dependencies.

```console
$ julia --project=. bin/intval2lean.jl check examples/square-product.toml SquareProduct.lean
'Intval2Lean.Generated.Case_SquareProduct.result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Changing the bottom-right upper bound to 9 makes Lean reject the claim, since $y=4$ attains 10. For other input languages, see the [MATLAB/INTLAB and C++/kv examples](docs/guide.md#use-results-from-another-language). To use a verified theorem from another Lean file, see the [Mathlib client example](examples/mathlib.jl).

Earlier releases used the name `Int2Lean`. Update Julia and Lean imports to `Intval2Lean` and regenerate certificates, or replay archived files at [the pre-rename revision](https://github.com/ryendo/Intval2Lean/tree/1f7a40e0eef857284e4cebcb52479abe51d4e187).
