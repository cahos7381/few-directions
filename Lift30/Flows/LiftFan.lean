/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftMenu

/-!
# Separated velocity cells and realization in a finite drawing
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap


abbrev Point := ℝ × ℝ

def ray (a b : Point) := (b.2-a.2)/(b.1-a.1)

def gap (δ : ℝ) (a b : Point) := δ < |b.1-a.1|

structure Fan (δ : ℝ) (a b c d : Point) : Prop where
  ab : gap δ a b
  ac : gap δ a c
  ad : gap δ a d
  bc : gap δ b c
  bd : gap δ b d
  cd : gap δ c d
  left : ray a b ≠ ray a c
  right : ray a b ≠ ray a d
  ends : ray a c ≠ ray a d

def marks (v z : ℤ → ℝ) (i : ℤ) : Point := (v i,z i)

structure Cluster (n m : ℕ) (A : Finset ℤ) : Prop where
  size : 6*m ≤ A.card
  inside : A ⊆ Tail.axis n

def Stars (v z : ℤ → ℝ) (δ : ℝ) (n m : ℕ) : Prop :=
  ∃ X U Y Z, Cluster n m X ∧ Cluster n m U ∧
    Cluster n m Y ∧ Cluster n m Z ∧
    ∀ a ∈ X, ∀ b ∈ U, ∀ c ∈ Y, ∀ d ∈ Z,
      Fan δ (marks v z a) (marks v z b) (marks v z c) (marks v z d)

structure Realizes (g : Tail.Grid ℤ) (J n : ℕ) (Q F : ℤ → ℂ) : Prop where
  injective : Set.InjOn Q (Tail.axis n)
  general : LineBound ((Tail.axis n).image Q) J
  reads : ∀ {i j}, i ∈ Tail.axis n → j ∈ Tail.axis n → i ≠ j →
    g.hit i j ∈ Tail.axis n → code (Q j - Q i) = F (g.hit i j)

structure Row (g : Tail.Grid ℤ) (v u τ z c : ℤ → ℝ) : Prop where
  pre : Tail.Preliminary g v u τ
  bounded : ∃ M : ℝ, ∀ i, |z i| ≤ M
  heights : ∀ i j, i ≠ j → z j-z i = c (g.hit i j)*(v j-v i)
  regular : Regular τ c
  plots : ∃ J, ∀ n, ∃ Q F, Realizes g J n Q F

variable {v u τ z c : ℤ → ℝ} {g : Tail.Grid ℤ} {δ : ℝ} {J n N : ℕ}
  {i j : ℤ} {Q F : ℤ → ℂ}

theorem apart (hδ : 0 < δ) (h : gap δ (marks v z i) (marks v z j)) : i ≠ j := by
  intro he
  subst j
  have he : δ < |v i-v i| := h
  rw [sub_self,abs_zero] at he
  exact hδ.not_gt he

theorem Row.ray_eq (h : Row g v u τ z c) (hne : i ≠ j) :
    ray (marks v z i) (marks v z j) = c (g.hit i j) :=
  (div_eq_iff (sub_ne_zero.mpr (h.pre.inj.ne hne.symm))).mpr (h.heights i j hne)

def translate (Q : ℤ → ℂ) (N : ℕ) := invFunOn Q (Tail.axis N)

def coords (v u z : ℤ → ℝ) (N : ℕ) (Q : ℤ → ℂ) : Coordinates :=
  ⟨v ∘ translate Q N,u ∘ translate Q N,z ∘ translate Q N⟩

theorem Realizes.back (h : Realizes g J N Q F) (hi : i ∈ Tail.axis N) :
    translate Q N (Q i) = i := h.injective.leftInvOn_invFunOn hi

theorem Row.chord (h : Row g v u τ z c) (hp : Realizes g J N Q F) (hi : i ∈ Tail.axis N)
    (hj : j ∈ Tail.axis N) (hne : i ≠ j) :
    Chord (coords v u z N Q) (Q i) (Q j) (tag τ c (g.hit i j)) := by
  constructor <;> simp only [coords,tag,comp_apply,hp.back hi,hp.back hj]
  · exact h.pre.inj.ne hne.symm
  · exact h.pre.hit _ _ hne
  exact h.heights _ _ hne

end Directions.BandGap.Lift.Incidence
