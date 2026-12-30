/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuGap
public import Lift30.Background.Structure.StableParity

/-!
# Sharp single-cell endpoint bounds for a fan against several circular layers
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
open Chord _root_.Directions.Torsion

open scoped ComplexConjugate
variable {h : ℕ} {P A T U V : Finset ℂ} {p a b : ℂ}

/-- A cell fixes one coset for the vertices and one coset for their
partners under the pole involution. -/
theorem cell (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1) (hu : ∀ x∈T, ‖x‖=1)
    (ha : ∀ x∈T, x^h=a) (hb : ∀ x∈T, (-fan p x)^h=b) :
    T.card ≤ 12+(if a^2=(code p)^h ∧ b=(-code p)^h then 1 else 0)*2 := by
  rcases eq_empty_or_nonempty T with hT|⟨u,hu'⟩
  · rw [hT,card_empty];omega
  let v := partner p u
  have hn := unit_ne (hu _ hu')
  have hv : v ≠ 0 := by
    have hx : u ≠ p := fun e => ho (e ▸ hu _ hu')
    have he := sub_ne_zero.mpr hx
    exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero he
      (by simpa only [map_ne_zero] using he : conj (u-p) ≠ 0))) hn
  let F := (Fu.ray p (conj p)).scale u v
  have hf : F.Proper := Fu.scale_proper (Fu.pole_proper ho) hn hv
  have hg : F.Mixed := Fu.scale_mixed (Fu.pole_mixed hp) hn hv
  have ht (x) (hx : x∈T) : (partner p x)^h=v^h := by
    change (partner p x)^h = (partner p u)^h
    rw [partner,partner,div_pow,div_pow,hb _ hx,hb _ hu',ha _ hx,ha _ hu']
  have hle : T.card ≤ (Fu.dom F h).card := by
    apply card_le_card_of_injOn (u⁻¹*·) _ (mul_right_injective₀ (inv_ne_zero hn)).injOn
    intro x hx
    refine mem_filter.mpr ⟨?_,v⁻¹*partner p x,?_,?_⟩
    · rw [mem_roots hh,mul_pow,inv_pow,ha _ hx,←ha _ hu',inv_mul_cancel₀ (pow_ne_zero _ hn)]
    · rw [mem_roots hh,mul_pow,inv_pow,ht _ hx,inv_mul_cancel₀ (pow_ne_zero _ hv)]
    rw [show F=(Fu.ray p (conj p)).scale u v from rfl,Form.scale_iff,
      mul_inv_cancel_left₀ hn,mul_inv_cancel_left₀ hv]
    exact Fu.ray_holds (hu _ hx) ho
  have d := Fu.graph_sample (h:=h) hf hg
  have hi := Fu.fourteen d hh
  split
  · omega
  rename_i hno
  by_contra! hc
  have hgap := Fu.dom_gap hh hf hg
  have he : (Fu.dom F h).card=14 := by omega
  obtain ⟨x,hx,hx'⟩ := Fu.maximal_antipodal d hh he
  have hy := d.holds x hx
  change F.Holds x (Fu.value F x) at hy
  change F.Holds (-x) (-Fu.value F x) at hx'
  unfold F at hy hx'
  rw [Form.scale_iff,Fu.ray_iff] at hy
  rw [Form.scale_iff,Fu.ray_iff,mul_neg,mul_neg] at hx'
  have hx₀ : x∈roots h := d.hx x hx
  have hy₀ : Fu.value F x ∈roots h := d.hy x hx
  have he' : v * Fu.value F x = -(u*x) := by linear_combination (hx'-hy)/2
  rw [he'] at hy
  have hs : (u*x)^2=code p := by
    rw [code,eq_div_iff (by simpa using hp : conj p≠0)]
    linear_combination -hy
  apply hno
  constructor
  · rw [←hs,←pow_mul,Nat.mul_comm,pow_mul,mul_pow,(mem_roots hh).mp hx₀,mul_one,ha _ hu']
  rw [←hs,sq]
  have ha' : u*x * (v * Fu.value F x) = -(u*x * (u*x)) := by rw [he',mul_neg]
  rw [←ha',mul_pow,mul_pow,mul_pow,(mem_roots hh).mp hx₀,(mem_roots hh).mp hy₀,
      mul_one,mul_one,←mul_pow]
  have ht' := hb u hu'
  rw [←partner_eq (hu _ hu') p,neg_neg] at ht'
  exact ht'.symm

/-- At most one cell can use the diameter bonus when the input cosets
remain distinct after squaring. -/
theorem total (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1) (hu : ∀ x∈T, ‖x‖=1)
    (ha : ∀ x∈T, x^h∈U) (hb : ∀ x∈T, (-fan p x)^h∈V)
    (hi : Set.InjOn (fun x : ℂ => x^2) ↑U) :
    T.card ≤ 12*U.card*V.card + 2 := by
  let f (x : ℂ) := (x^h,(-fan p x)^h)
  let S := U ×ˢ V
  let M (s : ℂ × ℂ) := s.1^2=(code p)^h ∧ s.2=(-code p)^h
  have hs : (↑T : Set ℂ).MapsTo f S := fun x hx => mem_product.mpr ⟨ha _ hx,hb _ hx⟩
  have hm : (S.filter M).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact Prod.ext (hi (mem_product.mp hx).1 (mem_product.mp hy).1
      (hx'.1.trans hy'.1.symm)) (hx'.2.trans hy'.2.symm)
  rw [card_eq_sum_card_fiberwise hs]
  have he (s : ℂ × ℂ) :
      (T.filter (fun x => f x=s)).card ≤ 12+(if M s then 1 else 0)*2 :=
    cell hh hp ho (fun _ hx => hu _ (mem_filter.mp hx).1)
      (fun _ hx => congrArg Prod.fst (mem_filter.mp hx).2)
      (fun _ hx => congrArg Prod.snd (mem_filter.mp hx).2)
  refine le_trans (sum_le_sum (fun s _ => he s)) ?_
  rw [sum_add_distrib,sum_const,←sum_mul,←card_filter,nsmul_eq_mul,
    show S.card = U.card*V.card from card_product ..]
  simp only [Nat.cast_id]
  rw [mul_comm _ 12,←mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right 2 hm) _

end HalfFan

end Directions.BandGap.Lift

