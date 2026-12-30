/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedCap
public import Lift30.Thresholds.DropStack
/-!
# Extremal savings force complete orbits of the largest admissible order
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F : PlaneMap} {w x y z : ℂ} {u : ℝ}

/-- The largest admissible order in K. -/
structure Largest (K : IntermediateField ℚ ℝ) (t : ℕ) : Prop where
  admissible : Admissible K t
  upper : ∀ r, Admissible K r → r≤t

theorem Largest.six (h : Largest K t) : 6≤t := h.upper _ (six_admissible K)

theorem largest_period (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] :
    Largest K (periodBound K) :=
  ⟨periodBound_admissible K,fun _ ha => ha.le_periodBound⟩

theorem Largest.torsion (h : Largest K t) (hu : u^2∈K) (hw : IsPrimitiveRoot w t)
    (ha : Axes K u w) (hx : Axes K u x) (hm : 0<m) (he : x^m=1) : x^t=1 := by
  have ht : 0<t := by have := h.six;omega
  have hb : 0<orderOf x :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,he⟩)
  have hc : 0<t.lcm (orderOf x) := Nat.lcm_pos ht hb
  have hroot := hw.pow_mul_pow_lcm (IsPrimitiveRoot.orderOf x) ht.ne' hb.ne'
  have hl := Nat.le_of_dvd hc (Nat.dvd_lcm_left ..)
  have ht' : 4≤t.lcm (orderOf x) := by have := h.six;omega
  have hupper (v : ℂ) (hv : IsPrimitiveRoot v (t.lcm (orderOf x))) (hz : Axes K u v) :
      t.lcm (orderOf x) ≤ t := by
    refine h.upper _ ⟨ht',v,hv,2*v.re,K.mul_mem (by norm_num) hz.1,?_⟩
    rw [Complex.inv_eq_conj (roots_unit hc ((mem_roots hc).mpr hv.pow_eq_one)),Complex.add_conj]
  have heq := le_antisymm
    (hupper _ hroot (Axes.mul hu (Axes.pow hu ha _) (Axes.pow hu hx _))) hl
  exact orderOf_dvd_iff_pow_eq_one.mp (heq ▸ Nat.dvd_lcm_right t (orderOf x))

theorem Largest.even (h : Largest K t) : Even t := by
  rcases Nat.even_or_odd t with he|ho
  · exact he
  have ht : 0<t := by have := h.six;omega
  obtain ⟨u,_,hu,hall⟩ := h.admissible.axes
  obtain ⟨_,w,hw,_⟩ := h.admissible
  have h₁ : Axes K u (-1) := ⟨by simp,0,K.zero_mem,by simp⟩
  have h₂ := h.torsion hu hw (hall _ ((mem_roots ht).mpr hw.pow_eq_one)) h₁
    (by decide : 0<2) (by norm_num)
  rw [ho.neg_one_pow] at h₂
  norm_num at h₂

structure Peak (P : Finset ℂ) (K : IntermediateField ℚ ℝ) (q t : ℕ) (F : PlaneMap) : Prop where
  size : P.card=q*t
  saving : (lines P).card+t=2*P.card
  largest : Largest K t
  unit : UnitSet (P.image F)
  exact : Exact (codes (P.image F)) t
  periodic : Periodic (P.image F) t

theorem peak_ellipse (hg : General P) (hp : Over K P) (hn : 10^6≤P.card)
    (ht : 6≤t) (hu : ∀ r, Admissible K r → r≤t) (hm : (lines P).card+t≤2*P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) : OnEllipse P := by
  obtain ⟨F,hF⟩ := ha
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  have hg' := hg.image_affine F
  rcases hF.five hg' (by omega) (by omega) with hd|⟨p,j,ho,_⟩
  · have he : EllipseOrCentre P := ⟨F,fun _ hx => hd _ (mem_image_of_mem F hx)⟩
    rcases he.cases with he|⟨p,hp',e⟩
    · exact he
    obtain ⟨q,r,hs,he⟩ := centred_cyclic_five hg hp' e (by omega) (by omega)
    obtain ⟨_,hq,ho,hl⟩ := hs.parameters
    have hb := hu _ (hp.pattern_order hs)
    have h₁ := Nat.mul_le_mul_right r hq
    have h₂ : (lines P).card+r=2*(q*r) := by rw [he,dir_add hq]
    have h₃ := ho.pos
    omega
  obtain ⟨he,hv⟩ := ho.twin hg' (by omega) (by omega)
  have h₁ := hv.direction_count
  have h₂ := hv.card
  rw [←he,hl,hc] at h₁
  rw [←he,hc] at h₂
  have := hu _ (twin_admissible hv (by omega) hp he)
  omega

theorem peak_of (hg : General P) (hp : Over K P) (hn : 10^6≤P.card)
    (ht : 6≤t) (hu : ∀ r, Admissible K r → r≤t) (hm : (lines P).card+t≤2*P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) :
    ∃ q F, Peak P K q t F := by
  obtain ⟨F,hF⟩ := peak_ellipse hg hp hn ht hu hm ha
  have hU : UnitSet (P.image F) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hF _ hy
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  obtain ⟨r,q,hx,hd,he,hp'⟩ := period_frame hU (by omega)
  rw [hc] at hd hp'
  rw [hl] at he
  have ha' : Admissible K r := by
    apply hp.admissible F (by omega) hx.periodic (Subset.refl _)
    rw [card_codes_affine,←card_lines]
    have := directions_pos (P:=P) (by omega)
    omega
  have := hu _ ha'
  have hr : r=t := by omega
  subst r
  exact ⟨q,F,by omega,by omega,⟨ha',hu⟩,hU,hx,hp' (by omega)⟩

theorem Five.fixed_peak (h : Five) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N≤P.card →
      ∀ K : IntermediateField ℚ ℝ, ∀ [FiniteDimensional ℚ K], Over K P →
      (lines P).card+periodBound K≤2*P.card → ∃ q F, Peak P K q (periodBound K) F := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N (10^6),?_⟩
  intro P hg hn K hK hp hm
  exact peak_of hg hp (by omega) (largest_period K).six (largest_period K).upper hm
    (hN P hg (by omega) (by omega))

theorem Five.bounded_peak (h : Five) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N≤P.card →
      ∀ K : IntermediateField ℚ ℝ, ∀ [FiniteDimensional ℚ K], Over K P →
      ∀ d, Module.finrank ℚ K≤d → (lines P).card+cap d≤2*P.card →
      2*Module.finrank ℚ K=(cap d).totient ∧ ∃ q F, Peak P K q (cap d) F := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N (10^6),?_⟩
  intro P hg hn K hK hp d hk hm
  have hd : 0<d := lt_of_lt_of_le Module.finrank_pos hk
  obtain ⟨q,F,he⟩ := peak_of hg hp (by omega) (six_le_cap hd)
    (fun _ ha => (admissible_eligible hk ha).le_cap) hm (hN P hg (by omega) (by omega))
  exact ⟨cap_degree hk he.largest.admissible,q,F,he⟩

end Directions.BandGap.Lift.Drop
