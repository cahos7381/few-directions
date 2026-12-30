/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichSlice

/-!
# From normalized views to homotheties and back
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Motion Dilations

variable {s₀ : ℂ → ℝ} {G : Finset Motion} {E : Finset (ℂ × ℂ)}

def fromView (s : ℂ → ℝ) (x : ℂ) := move (s x) x

theorem fromView_injective (s : ℂ → ℝ) : Function.Injective (fromView s) := by
  intro x y h
  have := congrArg offset h
  simpa [fromView] using this

theorem map_back (hv : Valid s₀ P) (hx : x ∈ P) (y : ℂ) :
    (fromView s₀ x).act (view s₀ (x,y)) = y := by
  simp only [fromView,Motion.act,move_scale (hv _ hx),move_offset,view,smul_inv_smul₀ (hv _ hx),
    sub_add_cancel]

theorem read_back (hv : Valid s₀ P) (hx : x ∈ P) (z : ℂ) :
    view s₀ (x,(fromView s₀ x).act z) = z :=
  (fromView s₀ x).injective (map_back hv hx _)

theorem sources_large (hv : Valid s₀ P) (he : E ⊆ P ×ˢ P)
    (hu : E.image (view s₀) ⊆ U) :
    E.card ≤ ∑ x ∈ P, (domain P U (fromView s₀ x)).card := by
  have hh (e : ℂ × ℂ) (h : e ∈ E) : e.1 ∈ P := (mem_product.mp (he h)).1
  conv_lhs => rw [←freq_sum hh]
  apply sum_le_sum
  intro x hx
  apply card_le_card_of_injOn (view s₀)
  · rintro ⟨u,v⟩ h
    obtain ⟨h,hx'⟩ := mem_filter.mp h
    change u=x at hx'
    subst u
    exact mem_filter.mpr ⟨hu (mem_image_of_mem _ h),by
      rw [map_back hv hx];exact (mem_product.mp (he h)).2⟩
  rintro ⟨u,v⟩ h ⟨w,z⟩ h' hh'
  have e₁ : u=x := (mem_filter.mp h).2
  have e₂ : w=x := (mem_filter.mp h').2
  subst u w
  exact Prod.ext rfl ((map_back hv hx v).symm.trans
    ((congrArg (fromView s₀ x).act hh').trans (map_back hv hx z)))

def centers (P U : Finset ℂ) (s : ℂ → ℝ) (K : ℕ) :=
  P.filter fun x => P.card ≤ 2*K*(domain P U (fromView s x)).card

theorem center_count (hn : 0 < P.card) (hv : Valid s₀ P) (he : E ⊆ P ×ˢ P)
    (hu : E.image (view s₀) ⊆ U) (hm : P.card^2 ≤ K*E.card) :
    P.card ≤ 2*K*(centers P U s₀ K).card := by
  let X := centers P U s₀ K
  let F := fun x => (domain P U (fromView s₀ x)).card
  have hs (x) (hx : x ∈ P) : 2*K*F x ≤ P.card+P.card*(2*K)*(if x ∈ X then 1 else 0) := by
    split
    · have hh : F x ≤ P.card := card_le_card_of_injOn (fromView s₀ x).act
        (fun _ h => (mem_filter.mp h).2) (fromView s₀ x).injective.injOn
      rw [mul_one,mul_comm P.card]
      exact (Nat.mul_le_mul_left _ hh).trans (Nat.le_add_left ..)
    next ht =>
      exact (le_of_not_ge (fun h => ht (mem_filter.mpr ⟨hx,h⟩))).trans (Nat.le_add_right ..)
  have hb := sum_le_sum hs
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,←card_as_sum] at hb
  have hx : P.filter (· ∈ X) = X := filter_mem_eq_inter .. |>.trans
    (inter_eq_right.mpr (filter_subset ..))
  rw [hx] at hb
  apply Nat.le_of_mul_le_mul_left _ hn
  change P.card*P.card ≤ P.card*(2*K*X.card)
  have ht : P.card^2 ≤ K*∑ x ∈ P, F x := hm.trans
    (Nat.mul_le_mul_left _ (sources_large hv he hu))
  linarith only [ht,hb]

theorem view_mass (hv : Valid s₀ P) (hs : X ⊆ P)
    (hm : ∀ x ∈ X, P.card ≤ K*(domain P U (fromView s₀ x)).card) :
    P.card*X.card ≤ K*((X ×ˢ P).filter fun e => view s₀ e ∈ U).card := by
  rw [mul_comm P.card,←smul_eq_mul,←sum_const,Dilations.card_as_sum,sum_product,mul_sum]
  apply sum_le_sum
  intro x hx
  rw [←card_as_sum]
  apply (hm x hx).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fromView s₀ x).act _ (fromView s₀ x).injective.injOn
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).2,by
    rw [read_back hv (hs hx)];exact (mem_filter.mp h).1⟩

theorem heavy_views (hn : 0 < P.card) (hv : Valid s₀ P)
    (hs : X ⊆ P) (hc : P.card ≤ C*X.card) (ht : (X.image s₀).card ≤ C)
    (hm : ∀ x ∈ X, P.card ≤ K*(domain P U (fromView s₀ x)).card)
    (hu : U.card ≤ L*P.card) :
    P.card^3 ≤ ((C*K)^2*L*C)*additive P := by
  let T := (X ×ˢ P).filter fun e => view s₀ e ∈ U
  have h₁ : P.card^2 ≤ C*K*T.card := by
    change P.card^2 ≤ C*K*((X ×ˢ P).filter fun e => view s₀ e ∈ U).card
    linarith only [Nat.mul_le_mul_left P.card hc,Nat.mul_le_mul_left C (view_mass hv hs hm)]
  have h₂ : T.image (view s₀) ⊆ U := image_subset_iff.mpr (fun _ h => (mem_filter.mp h).2)
  have h₃ : energy T (view s₀) ≤ C*additive P :=
    ((energy_sub (filter_subset ..) _).trans (heavy hs (fun _ h => hv _ (hs h)))).trans
      (Nat.mul_le_mul_right _ ht)
  have h₄ := (image_bound T (view s₀)).trans (Nat.mul_le_mul ((card_le_card h₂).trans hu) h₃)
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [Nat.pow_le_pow_left h₁ 2,Nat.mul_le_mul_left ((C*K)^2) h₄]

end Directions.BandGap.Lift.Rich
