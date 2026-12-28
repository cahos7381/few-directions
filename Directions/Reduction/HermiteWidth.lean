module

public import Directions.Reduction.HermiteNode

/-!
# Transverse degree loss by starting interpolation on a chosen track
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Hermite

open scoped Classical
open Wiring Jet Polynomial Vista
variable {P S A : Finset ℂ} {x y z p q a b : ℂ} {t u d h r : ℝ}
  {n m k i j : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]} {Q R : ℝ[X][X]}

theorem track_inj (hp : Regular P) :
    Function.Injective (fun x : P => track x.val) := by
  intro a b hab
  apply Subtype.ext
  change track a.val = track b.val at hab
  by_contra h
  have hn := hp.re_ne a.property b.property h
  exact hn (by simpa [track] using congrArg (fun F : ℝ[X] => F.coeff 1) hab)

theorem unique (hp : Regular P) (hq : Table P Q) (hr : Table P R)
    (hc : 2*deficit P < P.card) : Q = R := by
  apply eq_of_natDegree_lt_card_of_eval_eq Q R (track_inj hp)
  · intro x
    exact (hq.2 _ x.property).trans (hr.2 _ x.property).symm
  rw [Fintype.card_coe]
  exact lt_of_le_of_lt (max_le hq.1.1 hr.1.1) hc

theorem at_row (hr : Width k R) (x : ℂ) :
    (R.eval (track x)).natDegree ≤ k := by
  rw [← natDegree_map_eq_of_injective (f:=ofRealHom) ofReal_injective]
  have h := hr.2 _ (row_deg x)
  rwa [sectionAt,row,← show (mapRingHom ofRealHom) (track x) = (track x).map ofRealHom from rfl,
    eval₂_at_apply] at h

theorem begin_at (hp : Regular P) (hq : Table P Q) (hx : x ∈ P)
    (hk : 2*deficit P = k+1) (hc : k+1 < P.card) :
    ∃ R : ℝ[X][X], Width k R ∧ Q = Vista.place (Jet.weight P x ^ 2) x R := by
  have hd (y) (hy : y ∈ P) : (Jet.weight P y ^ 2).natDegree ≤ k+1 := by
    rw [natDegree_pow,weight_degree hp hy,hk]
  obtain ⟨S,hs,hd',he⟩ := Jet.step hp hx (Jet.squares hp) hd
  obtain ⟨R,hr,hw⟩ := Vista.interpolate (subset_regular hp (erase_subset ..)) hs hd'
  refine ⟨R,hr,unique hp hq ?_ (hk ▸ hc)⟩
  refine ⟨hk.symm ▸ higher (hd x hx) x hr,?_⟩
  intro y hy
  rw [Vista.place,eval_add,eval_mul,eval_sub,eval_C,eval_C,eval_X]
  by_cases h : y = x
  · simp [h]
  have hy' := mem_erase.mpr ⟨h,hy⟩
  rw [hw _ hy',← he _ hy',add_sub_cancel]

theorem prime_degree (hp : Regular P) (hq : Table P Q) (hx : x ∈ P)
    (hk : 2*deficit P = k+1) (hc : k+1 < P.card) :
    (prime Q x).natDegree ≤ k := by
  obtain ⟨R,hr,he⟩ := begin_at hp hq hx hk hc
  rw [he,prime,Vista.place,map_add,derivative_C,zero_add,derivative_mul,derivative_sub,
    derivative_X,derivative_C,sub_zero,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,
    sub_self,zero_mul,add_zero]
  exact at_row hr x

end Hermite

end Directions
