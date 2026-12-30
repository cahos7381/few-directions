module

public import Lift30.Background.Structure.BorderTypeOdd

/-!
# Symmetries of both equality shapes and their normalized parameters
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem Shifted.aut (h : Shifted P) (hn : 6≤P.card) : (automorphisms P).ncard=2 := by
  obtain ⟨F,g,q,hq,hg,hd,ha⟩ := h
  rw [transport_count F,ha]
  have hh : automorphisms (staggered g q)={AffineEquiv.refl _ _,Symmetry.reflection (-(g^q))} := by
    ext L
    simp only [automorphisms,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
    exact staggered_motion hg (by omega) hd
  rw [hh]
  exact Set.ncard_pair (staggered_nontrivial hg (by omega) hd).symm

theorem Missing.aut (h : Missing P) (hn : 6≤P.card) : (automorphisms P).ncard=1 := by
  obtain ⟨F,g,q,hq,hg,hd,ha⟩ := h
  rw [transport_count F,ha]
  have hh : automorphisms (punctured g q)={AffineEquiv.refl _ _} := by
    ext L
    exact punctured_motion hg (by omega) hd
  rw [hh,Set.ncard_singleton]

theorem available (hu : UnitSet A) (hn : 6≤A.card)
    (ho : Shifted A ∨ Missing A) (h : Attained A 2) : Windows A := by
  obtain ⟨hm,hf⟩ := ho.elim (fun x => x.total hn) (fun x => x.total hn)
  obtain ⟨F,hx,hv⟩ := (jamison_pair_first hu (by omega)).mp h
  exact Boundary.windows ⟨⟨AffineEquiv.refl _ _,fun _ hx' => hu _ hx'⟩,hm,hf,F,0,hx,hv⟩ hn

theorem odd_attained (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct g (4*q+1)) :
    Attained (punctured g q) 2 ↔ ((2*q+1:ℕ):ℝ)*(pi-angle g)<pi := by
  have hn := missing_count hg (by omega) hd
  constructor
  · intro h
    have hm : Missing (punctured g q) := ⟨AffineEquiv.refl _ _,g,q,hn,hg,hd,image_id⟩
    rcases available (punctured_unit hg) (by omega) (.inr hm) h with
      ⟨F,w,r,he,-⟩|⟨F,w,r,he,hw,hv,ht,ha⟩
    · omega
    have hr : r=q := by omega
    subst r
    have hh := (punctured_class hw hg hq hv hd).mp (affineClass_eq_iff.mpr ⟨F,ha⟩).symm
    rcases hh with h'|h'
    · rwa [h'] at ht
    rwa [h',angle,abs_arg_inv] at ht
  intro h
  exact (attainable_iff (punctured_unit hg) (by omega)).mpr (odd_witness hg hq hd h)

theorem even_attained (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q)) :
    Attained (staggered g q) 2 ↔
      (q:ℝ)*angle g<pi ∨ (Even q ∧ (q:ℝ)*angle (-g)<pi) := by
  have hn := staggered_count hg hq hd
  have hz : ‖-g‖=1 := by rw [norm_neg,hg]
  have hh : Distinct ((-g)^2) (2*q) := by rwa [neg_sq]
  constructor
  · intro h
    have hm : Shifted (staggered g q) := ⟨AffineEquiv.refl _ _,g,q,hn,hg,hd,image_id⟩
    rcases available (staggered_unit hg) (by omega) (.inl hm) h with
      ⟨F,w,r,he,hw,hv,ht,ha⟩|⟨F,w,r,he,-⟩
    · have hr : r=q := by omega
      subst r
      have hc := (staggered_class hw hg hq hv hd).mp (affineClass_eq_iff.mpr ⟨F,ha⟩).symm
      rcases hc with h'|h'|⟨ho,h'|h'⟩
      · exact .inl (by rwa [h'] at ht)
      · exact .inl (by rwa [h',angle,abs_arg_inv] at ht)
      · exact .inr ⟨ho,by rwa [h'] at ht⟩
      exact .inr ⟨ho,by rwa [h',←inv_neg,angle,abs_arg_inv] at ht⟩
    omega
  rintro (h|⟨ho,h⟩)
  · exact (attainable_iff (staggered_unit hg) (by omega)).mpr (even_witness hg hq hd h)
  have hc := (staggered_class hz hg hq hh hd).mpr (.inr (.inr ⟨ho,.inl rfl⟩))
  have hv := staggered_count hz hq hh
  exact ((attainable_iff (staggered_unit hz) (by omega)).mpr (even_witness hz hq hh h)).move hc

theorem positive_step (hg : ‖g‖=1) (hq : 3≤q)
    (hd : Distinct (g^2) (2*q)) (h : (q:ℝ)*angle g<pi) : 0<g.re := by
  obtain ⟨ha,hb⟩ := hd.weaken.range hg (by omega)
  have hl : (2:ℝ)≤q := by exact_mod_cast (show 2≤q by omega)
  have hh : angle g<pi/2 := by nlinarith
  rw [←cos_angle hg,←Real.cos_pi_div_two]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi ha.le (by linarith [Real.pi_pos]) hh

theorem early_class (hw : ‖w‖=1) (hg : ‖g‖=1) (hq : 3≤q)
    (hv : Distinct (w^2) (2*q)) (hd : Distinct (g^2) (2*q))
    (hw' : (q:ℝ)*angle w<pi) (hg' : (q:ℝ)*angle g<pi) :
    affineClass (staggered w q)=affineClass (staggered g q) ↔ w.re=g.re := by
  rw [staggered_class hw hg hq hv hd,cos_iff hw hg]
  refine ⟨?_,fun h => h.imp_right Or.inl⟩
  have hp := positive_step hg hq hd hg'
  have hr := positive_step hw hq hv hw'
  rintro (h|h|⟨-,h|h⟩)
  · exact .inl h
  · exact .inr h
  · rw [h,neg_re] at hr;linarith
  rw [h,neg_re,←conj_unit hg,conj_re] at hr
  linarith

end Turn.Margin

end Directions
