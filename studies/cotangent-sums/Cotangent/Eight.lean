/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.Descent
public import Cotangent.Exceptions

/-!
# Four non-diametral lines when the contacts repeat an antipode or a tangent
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

theorem halve_exceptional (hm : 0 < m) (he : Even m) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hx : exceptional (2*m) p) (hs : 8 < weight p (hits (2*m) p)) :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ ≠ 1 ∧ exceptional m q ∧ weight p (hits (2*m) p) ≤ weight q (hits m q) := by
  obtain ⟨t,ht⟩ := weighted_coset hm he ho hs
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (hits (2*m) p).card by
    have := tangent_bound ho (T:=hits (2*m) p) (fun _ h => roots_unit (by omega) (mem_hits.mp h).1)
    unfold weight at hs
    omega)
  have hh : 0 < 2*m := by omega
  have hu' := roots_unit hh (mem_hits.mp hu).1
  have hu₀ := unit_ne hu'
  let c := u⁻¹
  have hc : ‖c‖ = 1 := by rw [show c = u⁻¹ from rfl,norm_inv,hu',inv_one]
  have hcn := unit_ne hc
  have hq : ‖c*p‖ ≠ 1 := by rw [norm_mul,hc,one_mul]; exact ho
  have hd (x : ℂ) (hx : x^m = t) : c*x ∈ roots m := by
    rw [mem_roots hm,mul_pow,hx,←(ht u hu).1,←mul_pow]
    simp [c,hu₀]
  have hr (x : ℂ) (hx : x ∈ hits (2*m) p) : partner (c*p) (c*x) = c * partner p x := by
    have hx' := roots_unit hh (mem_hits.mp hx).1
    exact (Solo.rotate_through hc (through_partner hx' ho)).partner_eq
      (by rw [norm_mul,hc,hx',mul_one]) hq
  have hi (x) (hx : x ∈ hits (2*m) p) : c*x ∈ hits m (c*p) := by
    rw [mem_hits,hr x hx]
    refine ⟨hd x (ht x hx).1,hd _ (ht x hx).2,?_⟩
    rw [← mul_neg]
    exact fun he => (mem_hits.mp hx).2.2 (mul_left_cancel₀ hcn he)
  have hin := mul_right_injective₀ hcn
  refine ⟨c*p,mul_ne_zero hcn hp,hq,?_,Nat.add_le_add (card_le_card_of_injOn _ hi hin.injOn)
    (card_le_card_of_injOn (c*·) ?_ hin.injOn)⟩
  · rcases hx with ⟨x,hx,hx'⟩|⟨x,hx,y,hy,hn,hu,hv⟩
    · exact Or.inl ⟨_,hi x hx,by simpa only [mul_neg] using hi (-x) hx'⟩
    exact Or.inr ⟨_,hi x hx,_,hi y hy,hin.ne hn,by rw [hr x hx,hu],by rw [hr y hy,hv]⟩
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hi x hx,by rw [hr x hx,he]⟩

theorem exceptional_bound (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1)
    (ha : exceptional h p) : weight p (hits h p)≤8 := by
  induction h using Nat.strong_induction_on generalizing p with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with he|he
      · by_contra! hs
        obtain ⟨q,hq,hq',ha',hle⟩ := halve_exceptional (by omega) he hp ho ha hs
        exact hs.not_ge (hle.trans (ih m (by omega) (by omega) hq hq' ha'))
      exact (exceptional_odd he hh ho ha).trans (by decide)
    have hi := double_hits hh p
    have hx : exceptional (2*h) p := by
      rcases ha with ⟨x,hx,hy⟩|⟨x,hx,y,hy,hn,hf,hg⟩
      · exact Or.inl ⟨x,hi hx,hi hy⟩
      exact Or.inr ⟨x,hi hx,y,hi hy,hn,hf,hg⟩
    exact (double_weight hh p).trans ((exceptional_odd he (by omega) ho hx).trans (by decide))

theorem antipodal_bound (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1)
    (hx : x∈hits h p) (hx' : -x∈hits h p) : weight p (hits h p)≤8 :=
  exceptional_bound hh hp ho (.inl ⟨x,hx,hx'⟩)

theorem two_tangent_bound (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1)
    (hx : x∈hits h p) (hy : y∈hits h p) (hn : x≠y) (hu : partner p x=x)
    (hv : partner p y=y) : weight p (hits h p)≤8 :=
  exceptional_bound hh hp ho (.inr ⟨x,hx,y,hy,hn,hu,hv⟩)

end Cotangent
