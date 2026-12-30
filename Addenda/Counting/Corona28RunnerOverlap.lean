module

public import Addenda.Counting.Corona28RunnerSpray

/-!
# The size constraint forces a unique self-inverse point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b z x y : ℂ}

namespace Rosette

theorem unique (s : Solution X (fringe h r)) (hh : 0<h)
    (hx : x∈X∩X⁻¹) (hy : y∈X∪X⁻¹) (he : y^h=x^h) : y=x := by
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  have hn := unit_ne (s.unit _ hx)
  rw [inverse_iff] at hx'
  rcases mem_union.mp hy with hy|hy
  · have hp := s.labels.subset (mul_mem_mul hy hx')
    exact (mul_inv_eq_one₀ hn).mp (fringe_isolated hh hp (by
      rw [mul_pow,inv_pow,he,mul_inv_cancel₀ (pow_ne_zero _ hn)]))
  rw [inverse_iff] at hy
  have hp := s.labels.subset (mul_mem_mul hx hy)
  have hn' : y≠0 := by simpa using inv_ne_zero (unit_ne (s.unit _ hy))
  exact ((mul_inv_eq_one₀ hn').mp (fringe_isolated hh hp (by
    rw [mul_pow,inv_pow,←he,mul_inv_cancel₀ (pow_ne_zero _ hn')]))).symm

def extend (h : ℕ) (X : Finset ℂ) := Phase.lift h ((X∩X⁻¹).image (·^h))

theorem extension_size (s : Solution X (fringe h r)) (hh : 0<h) :
    (extend h X).card=(X∩X⁻¹).card*h := by
  have hu : UnitSet ((X∩X⁻¹).image (·^h)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [norm_pow,s.unit _ (mem_inter.mp hx).1,one_pow]
  rw [extend,card_lift hh hu,card_image_of_injOn]
  exact fun x hx y hy he => unique s hh hy (mem_union_left _ (mem_inter.mp hx).1) he

theorem extension_meet (s : Solution X (fringe h r)) (hh : 0<h) :
    (X∪X⁻¹) ∩ extend h X=X∩X⁻¹ := by
  ext y
  rw [mem_inter,extend,mem_lift hh,mem_image]
  constructor
  · rintro ⟨hy,x,hx,he⟩
    exact (unique s hh hx hy he.symm).symm ▸ hx
  exact fun hy => ⟨mem_union_left _ (mem_inter.mp hy).1, y,hy,rfl⟩

theorem extension_layer (s : Solution X (fringe h r)) (hh : 0<h) (hx : x∈X∩X⁻¹) :
    (X∪X⁻¹) ∪ extend h X ⊆ layer (h*(2*r+1)) x := by
  have hh' : 0<h*(2*r+1) := by positivity
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  have hn := unit_ne (s.unit _ hx)
  rw [inverse_iff] at hx'
  have hm : ∀ y∈X, y^(h*(2*r+1))=x^(h*(2*r+1)) := by
    intro y hy
    have hp := (mem_roots hh').mp (fringe_sub hh (s.labels.subset (mul_mem_mul hy hx')))
    rwa [mul_pow,inv_pow,mul_inv_eq_one₀ (pow_ne_zero _ hn)] at hp
  intro y hy
  rw [mem_layer hh' hn]
  rcases mem_union.mp hy with hy|hy
  · rcases mem_union.mp hy with hy|hy
    · exact hm _ hy
    rw [inverse_iff] at hy
    have hn' : y≠0 := by simpa using inv_ne_zero (unit_ne (s.unit _ hy))
    have hp := (mem_roots hh').mp (fringe_sub hh (s.labels.subset (mul_mem_mul hx hy)))
    rw [mul_pow,inv_pow,mul_inv_eq_one₀ (pow_ne_zero _ hn')] at hp
    exact hp.symm
  obtain ⟨z,hz,he⟩ := mem_image.mp ((mem_lift hh).mp hy)
  rw [←hm z (mem_inter.mp hz).1,pow_mul,pow_mul,he]

theorem overlap (s : Solution X (fringe h r)) :
    (X∩X⁻¹).Nonempty := by
  obtain ⟨x,hx,y,hy,he⟩ := mem_mul.mp (s.labels.symm.subset (fringe_one h r))
  exact ⟨x,mem_inter.mpr ⟨hx,inverse_iff.mpr ((eq_inv_of_mul_eq_one_right he) ▸ hy)⟩⟩

theorem count (s : Solution X (fringe h r)) (hh : 3≤h) :
    (X∩X⁻¹).card=1 ∧ ∀ x∈X∩X⁻¹, (X∪X⁻¹) ∪ extend h X=layer (h*(2*r+1)) x := by
  have hp : 0<h := by omega
  have hm := card_union_add_card_inter (X∪X⁻¹) (extend h X)
  rw [extension_meet s hp,extension_size s hp] at hm
  have hn := card_union_add_card_inter X X⁻¹
  rw [card_inv] at hn
  have he := s.width
  rw [fringe_size hp] at he
  obtain ⟨x,hx⟩ := overlap s
  have hle := card_le_card (extension_layer s hp hx)
  rw [card_layer (by positivity) (unit_ne (s.unit _ (mem_inter.mp hx).1))] at hle
  have hl : 0<(X∩X⁻¹).card := card_pos.mpr ⟨x,hx⟩
  have hc : (X∩X⁻¹).card=1 := by
    by_contra hf
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 2≤(X∩X⁻¹).card by omega)
    obtain ⟨f,hf'⟩ := Nat.exists_eq_add_of_le hh
    rw [hd,hf'] at hm
    rw [hd] at hn
    rw [hf'] at he hle
    nlinarith
  refine ⟨hc,fun y hy => eq_of_subset_of_card_le (extension_layer s hp hy) ?_⟩
  rw [card_layer (by positivity) (unit_ne (s.unit _ (mem_inter.mp hy).1))]
  rw [hc] at hm hn
  nlinarith

theorem anchor (s : Solution X (fringe h r)) (hh : 3≤h) : 1∈X ∨ 1∈-X := by
  obtain ⟨x,hx⟩ := overlap s
  have hi : x⁻¹∈X∩X⁻¹ := by
    rw [mem_inter,inverse_iff,inv_inv]
    rw [mem_inter,inverse_iff] at hx
    exact hx.symm
  have he := card_le_one.mp (count s hh).1.le _ hx _ hi
  have hn := unit_ne (s.unit _ (mem_inter.mp hx).1)
  have hv := sq_eq_one_iff.mp (show x^2=1 by rw [pow_two,←mul_inv_cancel₀ hn,←he])
  rcases hv with rfl|rfl
  · exact .inl (mem_inter.mp hx).1
  exact .inr (mem_neg.mpr ⟨_,(mem_inter.mp hx).1,neg_neg _⟩)

theorem paint (s : Solution X (fringe h r)) (hh : 3≤h) (h₁ : 1∈X) :
    ∃ C∈orientations (pairs r), spray h C=X := by
  have hp : 0<h := by omega
  have hn : 0<h*(2*r+1) := by positivity
  have hx : 1∈X∩X⁻¹ := mem_inter.mpr ⟨h₁,inverse_iff.mpr (by simpa)⟩
  obtain ⟨hc,hf⟩ := count s hh
  have hw := hf 1 hx
  rw [root_layer_one] at hw
  let C := (X.erase 1).image (·^h)
  have hs : C⊆pairs r := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have ht : x∈fringe h r := by simpa using s.labels.subset (mul_mem_mul hx h₁)
    exact ((mem_spray hp).mp ht).resolve_left hne
  have hC : Orientation (pairs r) C := by
    refine ⟨hs,?_⟩
    intro y hy
    have hv := unit_ne (pairs_unit _ _ hy)
    constructor
    · intro h₂ h₃
      obtain ⟨a,ha,ha'⟩ := mem_image.mp h₃
      obtain ⟨b,hb,hb'⟩ := mem_image.mp h₂
      obtain ⟨ha₀,ha⟩ := mem_erase.mp ha
      have hb := (mem_erase.mp hb).2
      have he := fringe_isolated hp (s.labels.subset (mul_mem_mul ha hb))
        (by rw [mul_pow,ha',hb',mul_inv_cancel₀ hv])
      have hd : a∈X∩X⁻¹ := mem_inter.mpr ⟨ha,inverse_iff.mpr
        ((eq_inv_of_mul_eq_one_right he) ▸ hb)⟩
      exact ha₀ (card_le_one.mp hc.le _ hd _ hx)
    intro hny
    obtain ⟨x,he⟩ := root_exists hp hv
    have hne : x≠1 := fun e => (mem_erase.mp hy).1 (by rw [←he,e,one_pow])
    have ht := (mem_roots hn).mpr (show x^(h*(2*r+1))=1 by
      rw [pow_mul,he];exact (mem_roots (by omega)).mp (mem_erase.mp hy).2)
    rw [←hw,mem_union,mem_union,inverse_iff] at ht
    rcases ht with (ht|ht)|ht
    · exact (hny (mem_image.mpr ⟨x,mem_erase.mpr ⟨hne,ht⟩,he⟩)).elim
    · exact mem_image.mpr ⟨_,mem_erase.mpr ⟨mt inv_eq_one.mp hne,ht⟩,by rw [inv_pow,he]⟩
    obtain ⟨v,hv,he'⟩ := mem_image.mp ((mem_lift hp).mp ht)
    exact ((mem_erase.mp hy).1 (by rw [←he,←he',card_le_one.mp hc.le _ hv _ hx,one_pow])).elim
  refine ⟨C,mem_orientations.mpr hC,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx
    apply (mem_spray hp).mpr
    by_cases he : x=1
    · exact .inl he
    exact .inr (mem_image_of_mem _ (mem_erase.mpr ⟨he,hx⟩))
  have h₀ := s.width
  have h₂ := (hC.solution hp).width
  omega

end Rosette

end Directions.Corona
