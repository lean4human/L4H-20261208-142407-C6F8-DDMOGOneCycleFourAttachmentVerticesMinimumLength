# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum length of one directed cycle with exactly four attachment vertices

## Original statement

    Take $p=1$ and $s=4$ in Question 1.10. A length $L\ge 3$ is feasible if a single directed cycle $\overrightarrow{C_L}$ is a four-node ornament on some finite difference distance magic oriented graph with its given DDM labeling, using the unshifted weighted sum in Definitions 1.4 and 1.5. Prove that the least feasible length is $16$. Exhibit feasibility at length $16$ and prove that every feasible length is at least $16$.

## Source or original work

    Aceska, Lort, Ripperger and Wilcher, Questions of minimality for DDMOGs and cycle ornaments, arXiv:2611.10196v1, §1.2 Question 1.10 at p = 1 and s = 4. Definitions 1.1–1.2 and 1.4–1.5 specify the weights, labelings and attachment.

## Definitions and assumptions

    The finite simple oriented base $G$ may have any order $n$ and may be edgeless. Keep its given DDM labeling $g$ by $\{1,\ldots,n\}$ and label the disjoint cycle bijectively by $\{n+1,\ldots,n+L\}$ via $h$. A DDM labeling is a consecutive bijection for which every vertex has the same incoming-neighbor label sum minus outgoing-neighbor label sum. For a cycle vertex $x$, put $w(x)=h(\operatorname{pred}x)-h(\operatorname{succ}x)$. The shift-zero weighted sum retains both internal arc sets and both labelings. A nonzero weight must satisfy $|w(x)|\le n$. If $w(x)=a>0$, add an arc from $x$ to the base vertex labeled $a$. If $w(x)=-a<0$, add the reverse arc. A zero weight adds no arc. The combined labeling must be DDM and exactly four distinct base vertices must be incident to cross arcs.
