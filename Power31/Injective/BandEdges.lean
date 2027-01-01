/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.BandBoxes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30.Row
variable {L : ℝ}

open _root_.Lift30
variable {ξ : ProbabilityMeasure Speed}

variable {t : ℤ} {p q r : people x L} {a b : labels x L}

open scoped ComplexConjugate

theorem corner {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : code (b-a) = code (c-a)) :
    code (b-a) = code (c-b) := by
  have hb : conj (b-a) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hab.symm)
  have hc : conj (c-a) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hac.symm)
  have hd : conj (c-b) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hbc.symm)
  rw [code,code,div_eq_div_iff hb hc] at he
  rw [code,code,div_eq_div_iff hb hd]
  simp only [map_sub] at he ⊢
  linear_combination he

theorem on_axis {m : ℕ} : i ∈ Tail.axis m ↔ i.natAbs ≤ m := by
  rw [Tail.axis,mem_Icc,←abs_le,←Int.natCast_natAbs,Int.ofNat_le]

theorem axis_le_real {m : ℕ} : i ∈ Tail.axis m ↔ |(i:ℝ)| ≤ m := by
  rw [Tail.axis,mem_Icc,←abs_le]
  exact_mod_cast Iff.rfl

theorem axis_shift {m : ℕ} {t : ℤ} (hi : i ∈ Tail.axis m) (ht : t ∈ Tail.axis m) :
    i+t ∈ Tail.axis (2*m) := by
  simp only [Tail.axis,mem_Icc] at hi ht ⊢
  omega

structure Drawn (x : State B) : Prop extends Anchored x where
  read : Rich.Physical ((system B).timeOf x)
  plots : Rich.Plots ((system B).timeOf x)

theorem drawn [IsFiniteMeasure μ] (h : (system B).Stationary μ)
    (hi : ∀ᵐ x ∂μ, Intact x) (hp : Rich.PhysicalLaw μ (system B).timeOf) :
    ∀ᵐ x ∂μ, Drawn x := by
  filter_upwards [anchored h hi,hp.read,hp.plots] with x hx h₁ h₂
  exact ⟨hx,h₁,h₂⟩

theorem Drawn.clique (h : Drawn x) (hj : (system B).Swap x t i j)
    (hk : (system B).Swap x t i k) (hne : j ≠ k) : (system B).Swap x t j k := by
  let m := i.natAbs+j.natAbs+k.natAbs
  obtain ⟨Q,F,hi,hr,ht,_⟩ := h.read m 0
  have ha : i ∈ Tail.axis m := on_axis.mpr (by unfold m; omega)
  have hb : j ∈ Tail.axis m := on_axis.mpr (by unfold m; omega)
  have hc : k ∈ Tail.axis m := on_axis.mpr (by unfold m; omega)
  have hj' := (system B).swap_ne hj
  have hk' := (system B).swap_ne hk
  have he : code (Q j-Q i) = code (Q k-Q i) := by
    rw [hr ha hb hj',hr ha hc hk',h.single.timeOf_eq hj,h.single.timeOf_eq hk]
  have he' := corner (hi.ne ha hb hj') (hi.ne ha hc hk') (hi.ne hb hc hne) he
  rw [code_sub_swap (Q j) (Q i)] at he'
  have hhit := (ht hb ha hc hj'.symm hne he').2.2
  rw [h.single.timeOf_eq ((system B).swap_symm hj)] at hhit
  exact hhit.symm ▸ h.timeOf hne

theorem Intact.finite_partners (h : Intact x) (t i : ℤ) :
    {k | (system B).Swap x t i k}.Finite := by
  obtain ⟨_,_,ha⟩ := h.affine
  apply (ha.small i t).subset
  intro k hk
  exact ⟨(system B).swap_ne ((system B).swap_symm hk),
    by rw [incidence,h.single.timeOf_eq ((system B).swap_symm hk)]⟩

theorem active (a : labels x L) : ∃ p q, p ≠ q ∧ joins x L p q a := by
  obtain ⟨p,q,h⟩ := a.property
  exact ⟨p,q,fun he => (system B).swap_ne h (congrArg Subtype.val he),h⟩

theorem edge_ne (ha : joins x L p q a) : p ≠ q :=
  fun he => (system B).swap_ne ha (congrArg Subtype.val he)

theorem reverse (ha : joins x L p q a) : joins x L q p a :=
  (system B).swap_symm ha

theorem Intact.edges (h : Intact x) (hne : p ≠ q) : ∃ a, joins x L p q a := by
  have ht := h.timeOf (show p.val ≠ q.val from fun he => hne (Subtype.ext he))
  exact ⟨⟨_,p,q,ht⟩,ht⟩

theorem Intact.unique (h : Intact x) (ha : joins x L p q a) (hb : joins x L p q b) :
    a = b := Subtype.ext (h.single ha hb)

theorem Drawn.join (h : Drawn x) (ha : joins x L p q a) (hb : joins x L p r a)
    (hne : q ≠ r) : joins x L q r a :=
  h.clique ha hb (fun he => hne (Subtype.ext he))

theorem Normal.cross (h : Normal x) (ha : joins x L p q a) :
    high x L p-high x L q = whenAt x L a*(along x L p-along x L q) := by
  rw [high,high,along,along,whenAt,←sub_div,←sub_div,h.swap ha,mul_div_assoc]

theorem Normal.sec (h : Normal x) (ha : joins x L p q a) :
    secTime (along x L) (high x L) p q = whenAt x L a := by
  rw [secTime,h.cross ha,mul_div_cancel_right₀ _
    (sub_ne_zero.mpr ((h.along_injective L).ne (edge_ne ha)))]

end Drawing
end Directions.BandGap.Lift.Rank.Wild
