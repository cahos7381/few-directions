/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Orders.ExampleMinimum
public import Facets31.Real.CGRealEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace RealModel.Cartesian

open GrowthTypes

variable {V : Finset (ℝ × ℝ)} {s : ℕ} {b : Bool}

/-- A noncollinear real template strictly above the baseline. -/
def Raised (V : Finset (ℝ × ℝ)) : Prop :=
  (∀ z ∈ V, 0 < z.2) ∧ ∃ p ∈ V, ∃ z ∈ V, ∃ w ∈ V,
    (z.1-p.1)*(w.2-p.2) ≠ (z.2-p.2)*(w.1-p.1)

/-- The rate for all sizes, uniformly with or without the marked points 0 and 1. -/
def AllSizes (V : Finset (ℝ × ℝ)) (s : ℕ) (b : Bool) : Prop :=
  1 ≤ s ∧ ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ k : ℕ, 2 ≤ k → ∀ mark : Bool,
    c*(k:ℝ)^s*factor b k ≤ (leastExcess V k mark:ℝ)^s*W k ∧
    (leastExcess V k mark:ℝ)^s*W k ≤ C*(k:ℝ)^s*factor b k

theorem all_sizes_iff : AllSizes V s b ↔ Law (liftTemplate V) s b := by
  constructor
  · rintro ⟨hs,c,C,hc,hC,h⟩
    refine ⟨hs,⟨c,hc,fun A ha => ?_⟩,⟨C,hC,fun k hk => ?_⟩⟩
    · have hl := (h _ ha false).1
      rw [least_eq] at hl
      have hm : Fibres.leastExcess (liftTemplate V) A.card false ≤
          ComplexGap.excess A (liftTemplate V) :=
        Nat.sInf_le (s:={e : ℕ | ∃ A' : Finset ℂ, Fibres.eligible false A.card A' ∧
          ComplexGap.excess A' (liftTemplate V) = e}) ⟨A,⟨rfl,by simp⟩,rfl⟩
      exact hl.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hm) _) (zero_le_one.trans (one_W _)))
    obtain ⟨A,hA,he⟩ := Fibres.minimum_attained (liftTemplate V) hk true
    have hu := (h k hk true).2
    rw [least_eq,←he] at hu
    exact ⟨A,(hA.2 rfl).1,(hA.2 rfl).2,hA.1,hu⟩
  intro hl
  obtain ⟨c,hc,h⟩ := hl.lower
  obtain ⟨C,hC,h'⟩ := hl.upper
  refine ⟨hl.positive,c,C,hc,hC,fun k hk mark => ?_⟩
  rw [least_eq]
  obtain ⟨A,hA,he⟩ := Fibres.minimum_attained (liftTemplate V) hk mark
  have h₁ := h A (hA.1.symm ▸ hk)
  rw [he,hA.1] at h₁
  obtain ⟨B,h₀,hb,hB,h₂⟩ := h' k hk
  have hm := Fibres.minimum_le hB h₀ hb (liftTemplate V) mark
  exact ⟨h₁,(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr hm) _) (zero_le_one.trans (one_W _))).trans h₂⟩

theorem raised_iff : Raised V ↔
    (∀ z ∈ liftTemplate V, 0 < z.2.re) ∧ Admissible (liftTemplate V) := by
  constructor
  · rintro ⟨hv,p,hp,z,hz,w,hw,hd⟩
    have hp' : ∀ t ∈ liftTemplate V, 0 < t.2.re := by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      exact hv a ha
    have ht : ∃ x ∈ V, ∃ y ∈ V, y.2 < x.2 := by
      by_contra! h
      have hx : z.2 = p.2 := le_antisymm (h _ hz _ hp) (h _ hp _ hz)
      have hy : w.2 = p.2 := le_antisymm (h _ hw _ hp) (h _ hp _ hw)
      exact hd (by rw [hx,hy]; ring)
    refine ⟨hp',⟨?_,?_,?_⟩⟩
    · intro t ht he
      have := hp' t ht
      simp [he] at this
    · obtain ⟨x,hx,y,hy,hlt⟩ := ht
      refine ⟨liftPoint x,mem_image_of_mem _ hx,liftPoint y,mem_image_of_mem _ hy,expanding ?_⟩
      have h₁ := hv x hx
      have h₂ := hv y hy
      change 1 < ‖(x.2:ℂ)/(y.2:ℂ)‖
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos h₁, abs_of_pos h₂]
      exact (one_lt_div h₂).mpr hlt
    refine ⟨liftPoint p,mem_image_of_mem _ hp,liftPoint z,mem_image_of_mem _ hz,
      liftPoint w,mem_image_of_mem _ hw,?_⟩
    unfold determinant liftPoint
    dsimp only
    exact sub_ne_zero.mpr (by exact_mod_cast hd)
  rintro ⟨hp,ht⟩
  refine ⟨fun z hz => hp _ (mem_image_of_mem liftPoint hz),?_⟩
  obtain ⟨p,hp,z,hz,w,hw,hd⟩ := ht.triangle
  obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
  obtain ⟨z,hz₁,rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw₁,rfl⟩ := mem_image.mp hw
  refine ⟨p,hp₁,z,hz₁,w,hw₁,?_⟩
  unfold determinant liftPoint at hd
  dsimp only at hd
  exact_mod_cast (sub_ne_zero.mp hd)

theorem example_iff (s r : ℕ) (b : Bool) :
    (∃ V : Finset (ℝ × ℝ), V.card=r ∧ Raised V ∧ AllSizes V s b) ↔
    1 ≤ s ∧ max 3 (s+1) ≤ r := by
  rw [← real_example_iff _ _ b]
  constructor
  · rintro ⟨V,hc,hv,hs⟩
    obtain ⟨hp,ha⟩ := raised_iff.mp hv
    exact ⟨_,(lift_card _).trans hc,real_lift _,hp,ha,all_sizes_iff.mp hs⟩
  rintro ⟨T,hc,hr,hp,ha,hl⟩
  refine ⟨T.image (fun p => (p.1.re,p.2.re)),?_,raised_iff.mpr ?_,all_sizes_iff.mpr ?_⟩
  · exact ((lift_card _).symm.trans (congrArg Finset.card (lift_re hr))).trans hc
  · rw [lift_re hr]; exact ⟨hp,ha⟩
  rw [lift_re hr]; exact hl

end RealModel.Cartesian

end ComplexGap


end Directions.Critical
