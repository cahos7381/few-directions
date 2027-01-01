/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricReal
public import Toric31.ToricMultiplierCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Joint

open Label Fibres Levels RealModel GrowthTypes
open scoped Pointwise Topology

variable {d n m h D r s f N : ℕ} {B : Finset (Grid d)}
variable {T : Finset Point} {p z w : Point} {q : Fin d → ℂ} {L U : Finset ℂ}

theorem ratio_card (hp : p.2≠0) (T : Finset Point) :
    (ratios T p).card=(Free.heights T).card := by
  have he : ratios T p=(Free.heights T).image (fun y => p.2/y) := by
    rw [Free.heights,image_image]
    rfl
  rw [he]
  apply card_image_of_injective
  intro x y h
  simp only [div_eq_mul_inv] at h
  exact inv_inj.mp (mul_left_cancel₀ hp h)

theorem ratio_real (hr : RealTemplate T) (hp : p∈T) : ∀ u∈ratios T p,u.im=0 := by
  intro u hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  simp [Complex.div_im,(hr _ hp).2,(hr _ hz).2]

theorem ratio_positive (hr : RealTemplate T) (hp : p∈T) (he : ∀ z∈T,z.2≠0)
    (hx : ∀ z∈T,0<z.2.re) : ∀ u∈ratios T p,0<u.re := by
  intro u hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  simp only [Complex.div_re,(hr _ hp).2,zero_mul,zero_div,add_zero]
  exact div_pos (mul_pos (hx _ hp) (hx _ hz)) (Complex.normSq_pos.mpr (he _ hz))

theorem admissible_sizes (ht : Admissible T) :
    3≤T.card ∧ 2≤(Free.heights T).card ∧ (Free.heights T).card≤T.card := by
  obtain ⟨p,hp,z,hz,hi⟩ := ht.ratio
  exact ⟨external_three ht,one_lt_card.mpr ⟨_,mem_image_of_mem Prod.snd hp,
    _,mem_image_of_mem Prod.snd hz,fun he => hi.ne_one (by rw [he,div_self (ht.external _ hz)])⟩,
    card_image_le⟩

theorem finite_profile (he : ∀ z∈T,z.2≠0) (hd : 1≤d) (hD : 0<D)
    (hl : Free.limitAt T d D) :
    ((Free.heights T).card=d+1 ∧ D<T.card-1) ∨
      (d+2≤(Free.heights T).card ∧
        ∃ p∈T, ∃ (q : Fin d → ℂ) (f N : ℕ) (B : Finset (Grid d)),
          Coordinates (ratios T p) q f B ∧ 0<N ∧ D=f.totient*N ∧
          (Free.heights T).card≤f*(d+N)) := by
  obtain ⟨ht,hlaw⟩ := positive_order he hd hD hl
  obtain ⟨p,hp,z,hz,hi⟩ := ht.ratio
  have hne : p.2≠z.2 := fun h => hi.ne_one (by rw [h,div_self (he _ hz)])
  let hb : Base T p z := ⟨he,hp,hz,hne⟩
  obtain ⟨q,f,B,N,hc,hN,hg,_,hL⟩ := pure_profile ht hlaw hb
  have h₁ : 1∈ratios T p := mem_image.mpr ⟨p,hp,div_self (he _ hp)⟩
  have hs := Volume.sizes_iff.mpr ⟨_,Volume.phase_necessary hc h₁ hg⟩
  rw [ratio_card (he _ hp)] at hs
  by_cases hh : (Free.heights T).card=d+1
  · have hm := external_three ht
    obtain ⟨_,⟨hr,hr'⟩,_⟩ := Free.height_spectrum he (s:=T.card-1) (by omega)
      (by omega) hh.le hd
    exact Or.inl ⟨hh,(hl.unique hd hr').symm ▸ hr⟩
  obtain ⟨_,_,hn,hu,_⟩ := hs
  have hr := positive hb (Strip.not_flat ht)
  refine Or.inr ⟨by omega,p,hp,q,f,rank T p z*N,B,hc,Nat.mul_pos hr hN,?_,?_⟩
  · rw [hl.unique hd hL,mul_comm (rank _ _ _),mul_assoc]
  exact hu.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hr) _))

theorem infinity_bound (he : ∀ z∈T,z.2≠0) (hd : 1≤d) (hl : Diverges T d) :
    d+2≤(Free.heights T).card ∧ (Free.heights T).card≤T.card := by
  refine ⟨?_,card_image_le⟩
  by_contra! h
  obtain ⟨ht,s,b,hs,hb⟩ := (divergence_iff he hd).mp hl
  exact hs.not_ge (Free.rank_bound ht (by omega) hb)

end Toric.Joint

end ComplexGap


end Directions.Critical
