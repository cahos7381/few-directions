module

public import Directions.Conic.PencilEnergy

/-!
# A fifth-root threshold from the normalized grid bound
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

open Wiring Wiring.Sectors
variable {P : Finset ℂ} {a b c p q x y : ℂ} {K i j H d A N Q : ℕ}
  {E : Finset (ℂ × ℂ)} {t r : ℂ × ℂ}

theorem rounded (hn : 0<N) : ∃ R : ℕ, 0<R ∧ N≤R^5 ∧ R^5≤32*N := by
  have hr : ∃ R : ℕ, N≤R^5 := ⟨N,Nat.le_self_pow (by decide) _⟩
  let s := Nat.find hr
  have hs : N≤s^5 := Nat.find_spec hr
  have ht : 0<s := by
    by_contra! hz
    rw [show s=0 by omega] at hs
    simp at hs
    omega
  refine ⟨s,ht,hs,?_⟩
  have hw : (s-1)^5<N := lt_of_not_ge (Nat.find_min hr (show s-1<s by omega))
  by_cases h : s=1
  · rw [h]; omega
  calc
    _ ≤ (2*(s-1))^5 := Nat.pow_le_pow_left (by omega) _
    _ = 32*(s-1)^5 := by ring
    _ ≤ 32*N := Nat.mul_le_mul_left _ hw.le

theorem budget {B : ℕ} (hd : 2≤d) (hn : 0<N) (hnr : d*N≤R^5) (hr : R^5≤32*(d*N))
    (hh : (16*Q*B*(32*d)^3)^5*H^5 ≤ N) (hb : A*N ≤ 8*H*(B*R^14)) :
    2*Q*A ≤ N^2 := by
  have hd' : 0<d := by omega
  have ht : 16*Q*B*(32*d)^3 * H ≤ R := by
    apply (Nat.pow_le_pow_iff_left (n:=5) (by decide)).mp
    rw [mul_pow]
    exact hh.trans ((Nat.le_mul_of_pos_left _ hd').trans hnr)
  apply Nat.le_of_mul_le_mul_right _ (show 0<N*(32*d)^3 by positivity)
  calc
    _ = (A*N)*(2*Q*(32*d)^3) := by ring
    _ ≤ (8*H*(B*R^14))*(2*Q*(32*d)^3) := Nat.mul_le_mul_right _ hb
    _ = 16*Q*B*(32*d)^3 * H * R^14 := by ring
    _ ≤ R*R^14 := Nat.mul_le_mul_right _ ht
    _ = (R^5)^3 := by ring
    _ ≤ (32*(d*N))^3 := Nat.pow_le_pow_left hr _
    _ = N^2 * (N*(32*d)^3) := by ring

theorem motion_cap (hp : Regular P) (hd : 2≤d) (hl : 0<L) (hn : 4≤P.card)
    (hm : (lines P).card ≤ d*P.card)
    (hh : (16*Q*(64*L^2*(4*L^2+4096))*(32*d)^3)^5*H^5 ≤ P.card) :
    2*Q*(slim P H ∩ usable P L).card ≤ P.card^2 := by
  have hp' : 0<P.card := by omega
  obtain ⟨R,hr,hs,ht⟩ := rounded (Nat.mul_pos (show 0<d by omega) hp')
  have hm' : (slopeSet P).card ≤ R^5 := by
    rw [card_lines] at hm
    exact card_image_le.trans (hm.trans hs)
  have he := keys_card hr hm' (thin_group hl (Finset.Subset.refl _))
  exact budget hd hp' hs ht hh ((scarce hp hn inter_subset_right inter_subset_left).trans
    (Nat.mul_le_mul_left _ he))

theorem many_motions (hd : 2≤d) (hq : 0<Q) :
    ∃ C N : ℕ, 0<C ∧ ∀ (P : Finset ℂ), Regular P → N≤P.card →
      (lines P).card≤d*P.card → ¬Chief P d → ∀ H : ℕ, C*H^5≤P.card →
        Q*(slim P H).card < P.card^2 := by
  obtain ⟨L,N,hl,hu⟩ := partners Unit hd (show 0<2*Q by omega) 1
  let C := (16*Q*(64*L^2*(4*L^2+4096))*(32*d)^3)^5
  have hd' : 0<d := by omega
  refine ⟨C,max N 4,by unfold C; positivity,?_⟩
  intro P hp hn hm he H hh
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have hb : 2*Q*(bare P L).card < P.card^2 := hu P hp hn hm he (fun _ _ => ())
  have h := motion_cap hp hd hl hn' hm hh
  have hs : slim P H \ usable P L ⊆ bare P L := by
    intro t ht
    obtain ⟨ht,hu⟩ := mem_sdiff.mp ht
    exact by_contra fun hm => hu (mem_sdiff.mpr ⟨(mem_filter.mp ht).1,hm⟩)
  have hq' := Nat.mul_le_mul_left (2*Q) (card_le_card hs)
  rw [←card_sdiff_add_card_inter (slim P H) (usable P L),Nat.mul_add]
  rw [Nat.mul_assoc] at hb h hq'
  rw [Nat.mul_assoc] at hq'
  omega

end Directions.ViewPencils
