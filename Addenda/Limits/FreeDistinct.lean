module

public import Addenda.Limits.FreeFaithful

/-!
# Short independence and nonzero subsums of each of the two rows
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

theorem Dissociated.inj (Q : Dissociated Y m) (hh : 0 < h) (hy : Y ⊆ roots h)
    (hx : x ∈ Y) (ht : y ∈ Y) (he : y^conductor = x^conductor) : y = x := by
  have hs := sound_id hh hy
  have hm : degree Y (face false y - face false x) = 0 := by
    have h₁ := face_degree hx false
    have h₂ := face_degree ht false
    simp only [degree,Pi.sub_apply,sum_sub_distrib] at h₁ h₂ ⊢
    omega
  have hp : dot Y id (face false y-face false x)^conductor=1 := by
    rw [dot_sub hs,face_dot ht,face_dot hx]
    simp only [Bool.false_eq_true,ite_false,id_eq,div_pow,he]
    exact div_self (pow_ne_zero _ (hs _ hx))
  have hb : ∀ i ∈ Y, -16 ≤ (face false y-face false x) i ∧ (face false y-face false x) i ≤ 16 := by
    intro i _
    have := face_bound false x i
    have := face_bound false y i
    simp only [Pi.sub_apply]
    omega
  have ha := Q.free _ hb hm hp y ht
  by_contra hn
  simp [face,hn] at ha

theorem Dissociated.nonzero (Q : Dissociated Y m) (hm : m ≤ 4) (hh : 0 < h) (hy : Y ⊆ roots h)
    (ha : A ⊆ Y) (hn : A.Nonempty) : ∑ x ∈ A, x ≠ 0 := by
  intro he
  obtain ⟨x,hx⟩ := hn
  have hk : covers conductor A.card := by
    have ht := card_le_card ha
    rw [Q.size] at ht
    exact fun k h₁ h₂ => full_cover _ h₁ (show k ≤ 8*4 by omega)
  have hz := sound_id hh hy x (ha hx)
  have h₁ : ∑ i ∈ A, ((1 : ℚ):ℂ)*id i = 0 := by simpa using he
  have h₂ : ∑ i ∈ ({x} : Finset ℂ), ((1 : ℚ):ℂ)*id i ≠ 0 := by simpa using hz
  obtain ⟨i,hi,j,hj,ht⟩ := link (weight:=fun _ => 1) (val:=id) hh hk (ha.trans hy) h₁
    (singleton_subset_iff.mpr hx) h₂
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  rw [div_pow,div_eq_iff (pow_ne_zero _ (sound_id hh hy i (ha (mem_singleton.mp hi ▸ hx)))),one_mul] at ht
  have hi' : i ∈ A := (singleton_subset_iff.mpr hx) hi
  exact hj' ((Q.inj hh hy (ha hi') (ha hj) ht).symm ▸ hi)

def strand (A : Finset ℂ) (s : Bool) := A ×ˢ ({s} : Finset Bool)

theorem Tile.side (b : Tile h p X r W) (ha : A ⊆ X) (hn : A.Nonempty) (s : Bool) :
    ∑ x ∈ A, (W x:ℂ)*mon r (x,s) ≠ 0 := by
  have hm : strand A s ⊆ marks X := product_subset_product ha (subset_univ _)
  have hc : (strand A s).card = A.card := by simp [strand]
  have ht : 0 < A.card := card_pos.mpr hn
  have hg : (strand A s).card < (marks X).card := by
    rw [mark_size,hc];have := card_le_card ha;omega
  have hu := b.proper _ hm (hc.symm ▸ ht) hg
  rw [strand,sum_product] at hu
  simp only [sum_singleton,bill,Atoms.val] at hu
  intro he
  apply hu
  rw [←zero_mul (if s then p else 1),←he,sum_mul]
  exact sum_congr rfl fun x _ => by ring

end Generic

end Trace

end Directions
