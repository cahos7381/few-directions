/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfPartial

/-!
# Normalizing an incomplete six-sector graph without losing the original points
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {m d : ℕ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ} {F : Form}

theorem Frame.kernel_any (h : Frame v T X Y m) (ht : 2<T.card)
    (he' : ∃ i∈T, ∀ j∈T,red v (Y j)^6=red v (Y i)^6) :
    ∃ d : ℕ, 0<d ∧ Nat.Coprime 6 d ∧
      ∀ z : ℂ, z∈roots d ↔ z∈roots (2*m) ∧ v (z-1)<1 := by
  obtain ⟨d,hd,he⟩ := circle_kernel v h.pos
  refine ⟨d,hd,?_,he⟩
  rw [show (6:ℕ)=2*3 by decide]
  apply Nat.Coprime.mul_left
  · apply (Nat.prime_two.coprime_iff_not_dvd).mpr
    rintro ⟨k,hk⟩
    have hw : (-1:ℂ)∈roots d := by rw [mem_roots hd,hk,pow_mul];simp
    have ht := ((he _).mp hw).2
    rw [show (-1:ℂ)-1= -2 by norm_num,v.map_neg,h.two] at ht
    exact lt_irrefl _ ht
  apply (Nat.prime_three.coprime_iff_not_dvd).mpr
  rintro ⟨k,hk⟩
  have hw (z) (hz : z∈roots 3) : v (z-1)<1 := by
    apply ((he z).mp _).2
    rw [mem_roots hd,hk,pow_mul,(mem_roots (by decide)).mp hz,one_pow]
  obtain ⟨i,hi,hi'⟩ := he'
  have hsq (j) (hj : j∈T) : red v (Y j)^2=red v (Y i)^2 := by
    have hu : v (Y j/Y i)=1 := by rw [map_div₀,h.uy hj,h.uy hi,div_one]
    have ht : v (((Y j/Y i)^2)^3-1)<1 := by
      rw [←pow_mul,←red_eq (by rw [map_pow,hu,one_pow]) (map_one v).le,red_one,red_pow hu,
        red_div (h.uy hj) (h.uy hi),div_pow,show (2:ℕ)*3=6 by decide,hi' _ hj,
        div_self (pow_ne_zero _ (red_unit (h.uy hi)))]
    have he' := cube_kernel hw ht
    rw [←red_eq (by rw [map_pow,hu,one_pow]) (map_one v).le,red_one,red_pow hu,
      red_div (h.uy hj) (h.uy hi),div_pow,div_eq_one_iff_eq (pow_ne_zero _ (red_unit (h.uy hi)))] at he'
    exact he'
  have hs : T.image (red v ∘ Y)⊆{red v (Y i),-red v (Y i)} := by
    apply image_subset_iff.mpr
    intro j hj
    rw [mem_insert,mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (hsq j hj)
  have hr := (card_le_card hs).trans card_le_two
  rw [card_image_of_injOn h.hj] at hr
  exact ht.not_ge hr

structure Entry (d : ℕ) (F : Form) (R : ℂ → ℂ → Prop) (w x a : ℂ) : Prop where
  input : x∈roots d
  direct : a∈roots d
  holds : F.Holds x (w*a)
  seen : R x (w*a)

structure Five (d : ℕ) (F : Form) (R : ℂ → ℂ → Prop) : Prop where
  pos : 0<d
  coprime : Nat.Coprime 6 d
  proper : F.Proper
  sees : ∀ w∈roots 6, w≠ -1 → ∃ x a, Entry d F R w x a

def Lifted (T : Finset ι) (X Y : ι → ℂ) (A B x y : ℂ) : Prop :=
  ∃ i∈T, X i=A*x ∧ Y i=B*y

theorem Frame.normal (h : Frame v T X Y m) (hf : F.Proper)
    (hg : ∀ i∈T,F.Holds (X i) (Y i)) (hc₀ : T.card=5)
    (he' : ∃ i∈T, ∀ j∈T,red v (Y j)^6=red v (Y i)^6) :
    ∃ d A B, A≠0 ∧ B≠0 ∧ (∀ z∈roots d,v (z-1)<1) ∧
      Five d (F.scale A B) (Lifted T X Y A B) := by
  obtain ⟨d,hd,hc,hk⟩ := h.kernel_any (by omega) he'
  obtain ⟨i,hi,he⟩ := he'
  have hx₀ := unit_ne (roots_unit h.pos (h.hx i hi))
  have hy₀ := unit_ne (roots_unit h.pos (h.hy i hi))
  have hx (j) (hj : j∈T) : X j/X i∈roots d := by
    apply (hk _).mpr
    exact ⟨by rw [mem_roots h.pos,div_pow,(mem_roots h.pos).mp (h.hx _ hj),
      (mem_roots h.pos).mp (h.hx _ hi),div_one],vratio (h.ux hi) (h.close _ hj _ hi)⟩
  have hy (j) (hj : j∈T) : (Y j/Y i)^6∈roots d := by
    have hu : v (Y j/Y i)=1 := by rw [map_div₀,h.uy hj,h.uy hi,div_one]
    apply (hk _).mpr
    constructor
    · rw [mem_roots h.pos,←pow_mul,mul_comm,pow_mul,div_pow,(mem_roots h.pos).mp (h.hy _ hj),
        (mem_roots h.pos).mp (h.hy _ hi),div_one,one_pow]
    rw [←red_eq (by rw [map_pow,hu,one_pow]) (map_one v).le,red_one,red_pow hu,
      red_div (h.uy hj) (h.uy hi),div_pow,he _ hj,div_self (pow_ne_zero _ (red_unit (h.uy hi)))]
  choose! w u hw hu hs using fun j hj => split_six hd hc (hy j hj)
  have hv (j) (hj : j∈T) : red v (Y j)=red v (Y i)*red v (w j) := by
    have hv' := valroot v hd (hu j hj)
    have ht := ((hk _).mp (hu j hj)).2
    have h₁ : red v (u j)=1 := (red_eq hv'.le (map_one v).le).mpr ht |>.trans (red_one v)
    have h₂ := congrArg (red v) (hs _ hj)
    rw [red_div (h.uy hj) (h.uy hi),red_mul (valroot v (by decide) (hw _ hj)).le hv'.le,
      h₁,mul_one,div_eq_iff (red_unit (h.uy hi)),mul_comm] at h₂
    exact h₂
  have inj : Set.InjOn w ↑T := by
    intro j hj k hk he
    apply h.hj hj hk
    change red v (Y j)=red v (Y k)
    rw [hv _ hj,hv _ hk,he]
  have size : (T.image w).card=5 := by rw [card_image_of_injOn inj,hc₀]
  obtain ⟨k,hk',hk₀⟩ := exists_mem_notMem_of_card_lt_card
    (show (T.image w).card<(roots 6).card by rw [size,card_roots (by decide)];decide)
  have all : T.image w=(roots 6).erase k := by
    apply eq_of_subset_of_card_le
    · intro z hz
      exact mem_erase.mpr ⟨fun e => hk₀ (e ▸ hz),image_subset_iff.mpr hw hz⟩
    rw [card_erase_of_mem hk',card_roots (by decide),size]
  have kn := unit_ne (roots_unit (by decide) hk')
  have bn := mul_ne_zero hy₀ (neg_ne_zero.mpr kn)
  refine ⟨d,X i,Y i*(-k),hx₀,bn,fun z hz => ((hk _).mp hz).2,
    hd,hc,scale_proper hf hx₀ bn,fun z hz hn => ?_⟩
  have hv' : -k*z∈T.image w := by
    rw [all,mem_erase]
    constructor
    · intro e
      exact hn (mul_left_cancel₀ (neg_ne_zero.mpr kn) (e.trans (by ring)))
    exact mul_mem_roots (by decide)
      ((mem_roots (by decide)).mpr (by
        rw [show (-k)^6=k^6 by ring];exact (mem_roots (by decide)).mp hk')) hz
  obtain ⟨j,hj,hwj⟩ := mem_image.mp hv'
  have hx' := (mul_div_cancel₀ (X j) hx₀).symm
  have hy' : Y j = Y i*(-k)*(z*u j) := by
    calc
      _ = Y i*(Y j/Y i) := (mul_div_cancel₀ _ hy₀).symm
      _ = _ := by rw [hs _ hj,hwj];ring
  refine ⟨X j/X i,u j,hx j hj,hu j hj,?_,j,hj,hx',hy'⟩
  rw [Form.scale_iff,←hx',←hy']
  exact hg _ hj

end Residue
end HalfFan

end Directions.BandGap.Lift

