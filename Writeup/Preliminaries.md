# Preliminaries

Shared Lean infrastructure used throughout the formalization: the space $\mathbb R^d$, partitions of $[0,T]$, cubes and balls, bounded $C^k$ functions, classical Hessians, weak $L^r$ convergence, and the oscillation modulus of Section 4. The library root `WeakPathwiseIto.lean` re-exports every public module.

@import "Preliminaries.svg" {code_block=false, caption="Module dependencies within Preliminaries"}

Subsections follow Lean import order; labels are mathematical English.

- [Bounded $C^k$ functions](Preliminaries/ContDiffBounded.md)
- [The oscillation modulus](Preliminaries/FunctionOscillation.md)
- [Euclidean space $\mathbb R^d$](Preliminaries/Rd.md)
- [Cubes and balls](Preliminaries/IsCubeOrBall.md)
- [Partitions of $[0,T]$](Preliminaries/Partition.md)
- [The classical Hessian](Preliminaries/SmoothHessian.md)
- [Weak and weak-$*$ $L^r$ convergence](Preliminaries/WeakLpTendsto.md)
- [Library root](Preliminaries/LibraryRoot.md)
