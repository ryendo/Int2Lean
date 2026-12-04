# Intval2Lean

## Benefits

- **Reuse verified numerical results in Lean proofs.** Intval2Lean turns a numerical bound into a Mathlib theorem. Once Lean has checked the proof, you can import the theorem as a lemma in other Lean 4 developments.
- **The theorem is independent of the numerical library’s correctness.** INTLAB, kv, IntervalArithmetic.jl or another solver proposes the bound. Lean’s kernel independently checks a proof that the bound holds for the exact inputs you supplied.

## How it works

Our initial design called for implementing floating-point interval arithmetic in Lean and running the numerical algorithm there. For a large matrix, that would require Lean to carry out the entire computation, including its rounding steps. Intval2Lean uses Julia to construct a proof from the numerical library’s preliminary calculations.

1. **Compute a candidate.** For example, take two copies of the matrix `[1 2; 3 4]`, treating each entry as a point interval. Interval addition returns `[2 4; 6 8]`.
2. **Translate the result into a proposition.** Intval2Lean records the input and output intervals with exact rational endpoints. The claim is that for every pair of real matrices in the input intervals, each entry of their sum lies in its stated output interval. Since the intervals here are singletons, this says exactly

```math
\begin{pmatrix}1&2\\3&4\end{pmatrix}
+\begin{pmatrix}1&2\\3&4\end{pmatrix}
=\begin{pmatrix}2&4\\6&8\end{pmatrix}.
```

3. **Generate and check the proof.** Julia uses the precomputed bounds to build a Lean proof. For a sum, it applies the library lemma `enclosed_add` for Mathlib matrices. If the input intervals are $[a,b]$ and $[c,d]$ and the proposed output is $[l,u]$, the kernel checks $l\le a+c$ and $b+d\le u$ at each entry. Its two checks for the top-left entry are $2\le 1+1$ and $1+1\le 2$. [Generated proof for this sum](examples/SquareSum.lean)

   ```lean
   theorem result (A : Family inputA) (B : Family inputB) :
       Encloses output (A.val + B.val) :=
     enclosed_add (by decide +kernel) A B
   ```

When endpoints are floating-point numbers, Intval2Lean translates their stored binary values into exact rationals for Lean to check.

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

### The generated proof file

`SquareProduct.lean` is a 21-line, 864-byte Lean source file. It imports `Intval2Lean.Matrix` and defines the exact rational intervals for the inputs (`inputA`, `inputB`), the eight scalar products (`termBounds`) and the four output entries (`output`). Its final theorem reads as follows. [Complete generated file](examples/SquareProduct.lean)

```lean
def output : Boxes 2 2 :=
  ![![⟨2, 3⟩, ⟨3, 4⟩], ![⟨5, 6⟩, ⟨8, 10⟩]]
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val * B.val) :=
  enclosed_mul termBounds (by decide +kernel) A B
#intval2lean_check result
#print axioms result
```

`Family inputA` means a real matrix with every entry in the corresponding input interval. The theorem therefore applies to every admissible pair of matrices. After the initial `lake build`, the following command compiles the certificate with Lean alone and writes the importable module `SquareProduct.olean`.

```sh
lake env lean -DwarningAsError=true -o SquareProduct.olean SquareProduct.lean
```

### Why proof checking can be fast

Julia supplies the term bounds in advance. For the bottom-right entry it supplies $[2,2]$ for $2\cdot1$ and $[6,8]$ for $y\cdot2$. Lean checks both against the input endpoints and checks that $[2+6,2+8]$ lies in $[8,10]$. Tightening the upper endpoint to 9 would require $2+8\le9$, so the check fails. The precompiled lemma `enclosed_mul` turns these finite checks into a theorem over the reals. [Exact checks and soundness proof](Intval2Lean/Matrix.lean)

Repeated interval blocks can share one proof. If every term of a length-$n$ dot product belongs to $[l,u]$, its sum belongs to $[nl,nu]$. For a product of two constant interval blocks, Lean can apply this lemma once for the whole block, even though the real entries may vary independently. For sparse matrices, a zero block is handled by a single zero-product lemma. [Block product lemmas](Intval2Lean/Quad.lean)

Larger products can use shorter proofs. For an exact integer product, Julia can encode each row as one integer in a sufficiently large base. Lean checks the packed row identities and the digit bounds that make them imply equality in every column. In a recorded benchmark on the same $12\times16$ by $16\times10$ input, the v0.3 certificate took **14.71 s** to check (35,824 bytes) and the v0.4 packed certificate took **2.19 s** (2,755 bytes). These are medians of three fresh Lean invocations per version with dependencies prebuilt, excluding Julia generation. [Packing lemma](Intval2Lean/RadixProduct.lean) · [Benchmark inputs and timings](docs/guide.md#version-04-replay-measurements)

## Scope and verification

- **Matrix and scalar operations.** Check sums, products, right quotients, norms, determinants, interval functions and more. For a right quotient, the proof also establishes invertibility of every admissible divisor. [Operation signatures and hypotheses](docs/operations.md)
- **Numbered eigenvalues.** For a real symmetric pencil $Av=\lambda Bv$ of order $n$, the certificate proves $B\succ0$. To enclose the $k$th eigenvalue in $[l,u]$, it suffices to prove that at most $k-1$ eigenvalues lie below $l$ and at most $n-k$ above $u$, counting multiplicity. On the dense path Julia supplies factors for the shifted matrices $A-lB$ and $uB-A$. Lean checks residual bounds and signs to establish the two counts for every symmetric pair in the input boxes. [Worked pencil and inertia argument](docs/guide.md#certify-an-eigenvalue-by-number)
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

For other input languages, see the [MATLAB/INTLAB and C++/kv examples](docs/guide.md#use-results-from-another-language). To use a verified theorem from another Lean file, see the [Mathlib client example](examples/mathlib.jl).

Earlier releases used the name `Int2Lean`. Update Julia and Lean imports to `Intval2Lean` and regenerate certificates, or replay archived files at [the pre-rename revision](https://github.com/ryendo/Intval2Lean/tree/1f7a40e0eef857284e4cebcb52479abe51d4e187).
