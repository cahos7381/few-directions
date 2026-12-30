/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleLens

/-!
# No frequency loss from the original chord length
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {g : Test} {E : Finset (ℂ × ℂ)}

def scenes (g : Test) (P : Finset ℂ) (S T : ℕ) :=
  P.offDiag.filter fun e => Doubles P e.1 e.2 ∧ |slope e.1 e.2| ≤ 1 ∧ Scene g P S T e.1 e.2

def shelf (g : Test) (P : Finset ℂ) (S T L k : ℕ) :=
  (scenes g P S T).filter fun e => bulk P L e.1 e.2 ∧ normClass P L e.1 e.2 = k

theorem shelf_pass (hc : Rank.Projection.Clean P) (hs : 0 < S) (g : Test) (T L k : ℕ) :
    Pass g P S T (shelf g P S T L k) := by
  rintro ⟨x,y⟩ he
  obtain ⟨he,_,hy⟩ := mem_filter.mp he
  obtain ⟨hh,hd,_,u,hu,hxu,ht,ρ,Z,hr,hz,hc',hl,hg⟩ := mem_filter.mp he
  obtain ⟨hx,hy',hxy⟩ := mem_offDiag.mp hh
  refine ⟨u,hu,ht,?_⟩
  intro p hp hclose
  obtain ⟨hp,hb,hk⟩ := mem_filter.mp hp
  obtain ⟨hh,_,ht',_⟩ := mem_filter.mp hp
  obtain ⟨_,hp,hxp⟩ := mem_offDiag.mp hh
  have hn : |(y-x).re| ≤ 32*|(p-x).re| := by
    have h₁ : ‖y-x‖ ≤ 16*‖p-x‖ := same_class hx hd hb (hy.trans hk.symm)
    have h₂ : ‖p-x‖ ≤ 2*|(p-x).re| := norm_direction hc hx hp hxp ht'
    linarith only [Complex.abs_re_le_norm (y-x),h₁,h₂]
  apply hg _ _ (filter_subset ..)
  intro z hz'
  by_cases he : x = z
  · subst z
    exact mem_filter.mpr ⟨hx,by simp [Close]⟩
  obtain ⟨ht,hz₀⟩ := hc' _ hz' he
  apply Lens.sector _ hc hs hx hp (hz hz') hxp he (hc.re_ne hx hy' hxy) hn hz₀ hr hclose
  rwa [ht]

theorem scene_bound (q : ℕ) (hc : Rank.Projection.Clean P)
    (hs : 0 < S) (hn : S ≤ P.card)
    (h : ∀ E : Finset (ℂ × ℂ), E ⊆ P.offDiag → Pass g P S T E →
      2*(q+1)*(2*(q+1)+1)*E.card < P.card^2) :
    q*(scenes g P S T).card < P.card^2 := by
  let a := 2*(q+1)
  let V := fun k => shelf g P S T a k
  let U := P.offDiag.filter fun e => ¬bulk P a e.1 e.2
  have h₁ : scenes g P S T ⊆ U ∪ (range (a+1)).biUnion V := by
    intro e he
    by_cases hb : bulk P a e.1 e.2
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,class_range P a e.1 e.2,
        mem_filter.mpr ⟨he,hb,rfl⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp he).1,hb⟩)
  have h₂ : a*(∑ k ∈ range (a+1), (V k).card) ≤ P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a+1 by omega)
    rw [←mul_assoc,mul_comm (a+1),mul_sum]
    calc
      _ ≤ ∑ _ ∈ range (a+1), P.card^2 := by
        apply sum_le_sum
        intro k _
        exact (h _ (fun _ he => (mem_filter.mp (mem_filter.mp he).1).1)
          (shelf_pass hc hs g T a k)).le
      _ = _ := by rw [sum_const,smul_eq_mul,card_range]
  have h₃ : a*U.card ≤ P.card^2 := (mul_comm ..).le.trans (short_fans P a)
  have h' := Nat.mul_le_mul_left a ((card_le_card h₁).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)))
  rw [mul_add] at h'
  have ha : a*(scenes g P S T).card ≤ P.card^2+P.card^2 :=
    h'.trans (Nat.add_le_add h₃ h₂)
  unfold a at ha
  rw [mul_assoc,add_mul,one_mul] at ha
  by_cases he : (scenes g P S T).card = 0
  · rw [he,mul_zero];exact pow_pos (hs.trans_le hn) _
  omega

end Directions.BandGap.Lift.Angles
