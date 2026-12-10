# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s recurrence conjecture for width-two one-defect three-colourings (OEIS A229580)

## Original statement

    For each positive integer $n$, let $a(n)$ be the number of $n\times 2$ arrays with entries in $\{0,1,2\}$ satisfying two conditions. Exactly one bond has equal entries at its two cells, and the colours that appear are introduced in the order $0,1,2$ when the array is read from left to right in each row and from top to bottom.
    
    The bonds join $(i,0)$ to $(i,1)$ for $0\le i<n$, and $(i,1)$ to $(i+1,0)$ for $0\le i<n-1$.
    
    Is the empirical recurrence
    $$
    a(n)=8a(n-1)-16a(n-2)
    $$
    valid for every integer $n\ge 4$?

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229580 (2013), NAME, OFFSET, and FORMULA (%F), first line.

## Definitions and assumptions

    A colour may be absent. If colour $b$ occurs, every smaller colour must occur earlier in row-major order. The recurrence is an equality in $\mathbb{Z}$.
