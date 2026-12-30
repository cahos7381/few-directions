/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfField

/-!
# Bounds for each ordered pair of endpoint layers
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Chord _root_.Directions.Torsion

open scoped ComplexConjugate
variable {h : ℕ} {p a b x : ℂ}

/-- The first endpoints of chords between layers a and b through p. -/
def band (h : ℕ) (p a b : ℂ) :=
  (Directions.layer h a).filter fun x => partner p x ∈ Directions.layer h b

structure Row (h : ℕ) (p a b : ℂ) : Prop where
  pos : 0<h
  nz : p≠0
  off : ‖p‖≠1
  left : ‖a‖=1
  right : ‖b‖=1

def Free (r : ℂ) : Prop := ∀ k : ℕ, 0<k → r^k≠1

namespace Row
variable (d : Row h p a b)
include d

theorem first (hx : x∈band h p a b) : ‖x‖=1 :=
  layer_unit d.pos d.left (mem_filter.mp hx).1

theorem last (hx : x∈band h p a b) : ‖partner p x‖=1 :=
  layer_unit d.pos d.right (mem_filter.mp hx).2

theorem rev : Row h p b a := ⟨d.pos,d.nz,d.off,d.right,d.left⟩

theorem reverse_le : (band h p a b).card ≤ (band h p b a).card := by
  apply card_le_card_of_injOn (partner p)
  · intro x hx
    rw [mem_coe,band,mem_filter,((through_partner (d.first hx) d.off).swap.partner_eq (d.last hx) d.off)]
    exact ⟨(mem_filter.mp hx).2,(mem_filter.mp hx).1⟩
  intro x hx y hy e
  exact (Fu.pole_proper d.off).inject (Fu.ray_holds (d.first hx) d.off)
    (by rw [e];exact Fu.ray_holds (d.first hy) d.off)

theorem reverse : (band h p a b).card = (band h p b a).card :=
  d.reverse_le.antisymm d.rev.reverse_le

theorem chart : Fu.Sample (band h p a b) (fun x => x/a) (fun x => partner p x/b) h
    ((Fu.ray p (conj p)).scale a b) := by
  have ha := unit_ne d.left
  have hb := unit_ne d.right
  refine ⟨fun _ _ _ _ e => (div_left_inj₀ ha).mp e,?_,?_,?_,
    Fu.scale_proper (Fu.pole_proper d.off) ha hb,Fu.scale_mixed (Fu.pole_mixed d.nz) ha hb,?_⟩
  · intro x hx y hy e
    have he : partner p x=partner p y := (div_left_inj₀ hb).mp e
    exact (Fu.pole_proper d.off).inject (Fu.ray_holds (d.first hx) d.off)
      (by rw [he];exact Fu.ray_holds (d.first hy) d.off)
  · intro x hx
    rw [mem_roots d.pos,div_pow,(mem_layer d.pos ha).mp (mem_filter.mp hx).1,
      div_self (pow_ne_zero _ ha)]
  · intro x hx
    rw [mem_roots d.pos,div_pow,(mem_layer d.pos hb).mp (mem_filter.mp hx).2,
      div_self (pow_ne_zero _ hb)]
  intro x hx
  rw [Form.scale_iff,mul_div_cancel₀ _ ha,mul_div_cancel₀ _ hb]
  exact Fu.ray_holds (d.first hx) d.off

theorem nonanti (hr : Free (b/a)) {u v : ℂ} (hu : u∈roots h) (hv : v∈roots h)
    (he : ((Fu.ray p (conj p)).scale a b).Holds u v) :
    ¬((Fu.ray p (conj p)).scale a b).Holds (-u) (-v) := by
  intro hf
  rw [Form.scale_iff,Fu.ray_iff] at he
  rw [Form.scale_iff,Fu.ray_iff] at hf
  have ht : b*v= -(a*u) := by linear_combination (hf-he)/2
  have hh := d.pos
  apply hr (2*h) (by omega)
  have hw := congrArg (fun x : ℂ => x^(2*h)) ht
  simp only [(even_two_mul h).neg_pow,mul_pow] at hw
  have hu' : u^(2*h)=1 := by rw [mul_comm,pow_mul,(mem_roots hh).mp hu,one_pow]
  have hv' : v^(2*h)=1 := by rw [mul_comm,pow_mul,(mem_roots hh).mp hv,one_pow]
  rw [hu',hv',mul_one,mul_one] at hw
  rw [div_pow,hw,div_self (pow_ne_zero _ (unit_ne d.left))]

theorem twelve (hr : Free (b/a)) : (band h p a b).card≤12 := by
  let F := (Fu.ray p (conj p)).scale a b
  have hd := d.chart
  have hs : (band h p a b).card ≤ (Fu.dom F h).card := by
    apply card_le_card_of_injOn (fun x => x/a) _ hd.hi
    exact fun x hx => mem_filter.mpr ⟨hd.hx x hx,_,hd.hy x hx,hd.holds x hx⟩
  by_contra! hc
  have ht := Fu.dom_gap d.pos hd.proper hd.mixed
  have hg := Fu.graph_sample (h:=h) hd.proper hd.mixed
  have hm := Fu.fourteen hg d.pos
  have he : (Fu.dom F h).card=14 := by unfold F at *;omega
  obtain ⟨x,hx,ha⟩ := Fu.maximal_antipodal hg d.pos he
  exact d.nonanti hr (hg.hx _ hx) (hg.hy _ hx) (hg.holds _ hx) ha

theorem two (hr : Free (b/a)) (hi : IsIntegral ℤ (b/a)) :
    (band h p a b).card≤2 := by
  have hd := d.chart
  refine of_integral (p:=p/a) (q:=b*conj p) d.pos hd.hi hd.hj hd.hx hd.hy ?_
    (by rw [norm_div,d.right,d.left,div_one]) hi hr
  intro x hx
  have he := through_partner (d.first hx) d.off
  unfold Through at he
  have ha := unit_ne d.left
  have hb := unit_ne d.right
  field_simp
  linear_combination he

end Row
end Residue
end HalfFan

end Directions.BandGap.Lift

