module

public import Addenda.Limits.FreeLinks

/-!
# Paths lift to bounded homogeneous exponent vectors
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}

def labels (Y : Finset ℂ) (r u : ℂ) (n : ℕ) (a : Mark) (e : ℂ → ℤ) :=
  degree Y e = height Y a.2 ∧ (∀ y ∈ Y, -(n:ℤ) ≤ e y ∧ e y ≤ n) ∧
    (u * dot Y id e)^conductor = (mon r a)^conductor

theorem step (hh : 0 < h) (hy : Y ⊆ roots h)
    (hi : labels Y r u n a e) (hx : x ∈ Y) (ht : y ∈ Y)
    (he : freq r (productOf Y) (c,y)^conductor = freq r (productOf Y) (a,x)^conductor) :
    labels Y r u (n+1) c (e + face a.2 x - face c.2 y) := by
  obtain ⟨hd,hm,hf⟩ := hi
  have hs := sound_id hh hy
  refine ⟨?_,?_,?_⟩
  · have h₁ := face_degree hx a.2
    have h₂ := face_degree ht c.2
    simp only [degree,Pi.sub_apply,Pi.add_apply,sum_sub_distrib,sum_add_distrib] at hd h₁ h₂ ⊢
    omega
  · intro z hz
    have h₁ := hm _ hz
    have h₂ := face_bound a.2 x z
    have h₃ := face_bound c.2 y z
    simp only [Pi.sub_apply,Pi.add_apply]
    omega
  have hu := dot_ne hs (face c.2 y)
  have hn : y ≠ 0 := hs y ht
  rw [factor_dot hn ht] at hu
  dsimp only [freq] at he
  rw [dot_sub hs,dot_add hs,factor_dot (x:=x) (hs x hx) hx,factor_dot hn ht,
      mul_div_assoc',←mul_assoc,div_pow,mul_pow (u *_),hf,←mul_pow,←he,
      mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ hu)]

def field (X Y : Finset ℂ) (r u : ℂ) (n : ℕ) :=
  (marks X).filter fun i => ∃ e, labels Y r u n i e

theorem field_mono (X Y : Finset ℂ) (r u : ℂ) (n : ℕ) :
    field X Y r u n ⊆ field X Y r u (n+1) := by
  intro i hi
  obtain ⟨hi,e,hd,hm,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,e,hd,fun y hy => by have := hm _ hy;omega,he⟩


variable (g : Ref h conductor p Y (productOf Y)) (b : Tile h p X r W)

include g b

theorem expand (hu : u ∈ X) (n : ℕ) :
    min (n+1) (marks X).card ≤ (field X Y r u n).card := by
  induction n with
  | zero =>
    apply le_trans (min_le_left ..)
    apply card_pos.mpr
    refine ⟨(u,true),mem_filter.mpr ⟨mem_marks.mpr hu,(0 : ℂ → ℤ),?_⟩⟩
    simp [labels,degree,height,dot,mon]
  | succ n ih =>
    have hm := field_mono X Y r u n
    by_cases h₂ : (field X Y r u n).card < (marks X).card
    · have hs : field X Y r u n ⊆ marks X := filter_subset ..
      obtain ⟨i,hi,j,hj,x,hx,y,hy,he⟩ := link_marks g b hs (by omega) h₂
      obtain ⟨hj,hnj⟩ := mem_sdiff.mp hj
      obtain ⟨_,e,hd⟩ := mem_filter.mp hi
      have ht := step g.pos g.sub hd hx hy he
      have hh := card_lt_card ((ssubset_iff_of_subset hm).mpr ⟨j,mem_filter.mpr ⟨hj,_,ht⟩,hnj⟩)
      omega
    exact le_trans (by omega) (card_le_card hm)

theorem lift :
    ∃ u ∈ X, ∃ L : Mark → ℂ → ℤ, ∀ a ∈ marks X, labels Y r u 7 a (L a) := by
  obtain ⟨u,hu⟩ := b.pos
  have hm := expand g b hu 7
  rw [min_eq_right (show (marks X).card ≤ 7+1 by rw [mark_size];have := b.size;omega)] at hm
  have he := eq_of_subset_of_card_le (show field X Y r u 7 ⊆ marks X from filter_subset ..) hm
  have hs : ∀ i ∈ marks X, ∃ e, labels Y r u 7 i e := by
    intro i hi
    exact (mem_filter.mp (he.symm ▸ hi : i ∈ field X Y r u 7)).2
  choose! L hL using hs
  exact ⟨u,hu,L,hL⟩

end Generic

end Trace

end Directions
