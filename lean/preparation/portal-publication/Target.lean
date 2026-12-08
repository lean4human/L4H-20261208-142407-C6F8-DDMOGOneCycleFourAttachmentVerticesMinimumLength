import Mathlib

open scoped BigOperators

open Classical in
/-- The weight is the incoming neighbor label sum minus the outgoing sum. -/
noncomputable def FourNodeOneCycle.weight {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) (v : V) : ℤ :=
  (∑ u, if u ∈ {u | G.Adj u v} then g u else 0) -
    (∑ u, if u ∈ {u | G.Adj v u} then g u else 0)

/-- A DDM labeling uses labels 1 through the order and has a common weight. -/
def FourNodeOneCycle.IsDDMLabeling {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) : Prop :=
  Set.BijOn g Set.univ (Set.Icc (1 : ℤ) (Fintype.card V : ℤ)) ∧
    ∃ k : ℤ, ∀ v, FourNodeOneCycle.weight G g v = k

/-- A single copy of a consistently directed cycle. -/
abbrev FourNodeOneCycle.Positions (L : ℕ) := Fin 1 × Fin L

def FourNodeOneCycle.cycle (L : ℕ) [NeZero L] :
    Digraph (FourNodeOneCycle.Positions L) :=
  ⟨fun x y => y = (x.1, x.2 + 1)⟩

/-- Definition 1.4 at shift zero. An ornament vertex of positive weight a
sends an arc to the base vertex labeled a. Negative weight reverses the arc. -/
noncomputable def FourNodeOneCycle.weightedJoin {V W : Type} [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Digraph (V ⊕ W) where
  Adj
    | .inl v, .inl u => G.Adj v u
    | .inr x, .inr y => H.Adj x y
    | .inl v, .inr x => FourNodeOneCycle.weight H h x = -g v
    | .inr x, .inl v => FourNodeOneCycle.weight H h x = g v

open Classical in
/-- Count the distinct base vertices incident to cross arcs. -/
noncomputable def FourNodeOneCycle.attachmentVertices {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Finset V :=
  Finset.univ.filter fun v => ∃ x,
    (FourNodeOneCycle.weightedJoin G g H h).Adj (.inl v) (.inr x) ∨
    (FourNodeOneCycle.weightedJoin G g H h).Adj (.inr x) (.inl v)

/-- Definition 1.5 with exactly four attachment vertices and the given base labeling. -/
def FourNodeOneCycle.IsAttachment {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Prop :=
  Set.BijOn h Set.univ
    (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W)) ∧
  (∀ x, FourNodeOneCycle.weight H h x = 0 ∨
    ∃ v, |FourNodeOneCycle.weight H h x| = g v) ∧
  Std.Asymm (FourNodeOneCycle.weightedJoin G g H h).Adj ∧
  FourNodeOneCycle.IsDDMLabeling (FourNodeOneCycle.weightedJoin G g H h) (Sum.elim g h) ∧
  (FourNodeOneCycle.attachmentVertices G g H h).card = 4

/-- A feasible length is realized on a finite oriented base with a DDM labeling. -/
def FourNodeOneCycle.feasibleLengths : Set ℕ :=
  {L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ)
      (h : FourNodeOneCycle.Positions L → ℤ),
      Std.Asymm G.Adj ∧ FourNodeOneCycle.IsDDMLabeling G g ∧
        FourNodeOneCycle.IsAttachment G g (FourNodeOneCycle.cycle L) h}

/-- At p = 1 and s = 4, length sixteen is feasible and is a lower bound. -/
def wishpool_target_prop : Prop :=
  IsLeast FourNodeOneCycle.feasibleLengths 16
