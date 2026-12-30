/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketInverse
public import Frontier.Windows.PacketTarget
public import Frontier.Windows.PacketNeighbors

/-!
# Long translated packets of observations with a common displacement
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open Motion Dilations Sift LineBound Escape28.Clock

theorem either_large (q K D : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P X Y : Finset ℂ} {T : ℕ}
      {G : ℕ → Finset ℂ} {s : ℂ → ℂ} {E : Finset (ℂ × ℂ)},
      X.card ≤ D*T → P.card ≤ D*T → (∀ i < T, (G i).card ≤ K) →
      E ⊆ X ×ˢ P → E ⊆ goodFrames Y (tickets T G) s → 0 < T → T^2 ≤ q*E.card →
      T ≤ q*D*P.card ∧ (∀ B, (LineBound X B ∨ LineBound P B) → P.card ≤ C*B ∨
        ∃ d, ∃ A ⊆ parallel E d, P.card ≤ C*A.card ∧ A.card^3 ≤ C*additive A) := by
  let A := q*D^2 + q*D*K^5
  obtain ⟨C,hc,h⟩ := packet_inverse A
  refine ⟨C,hc,?_⟩
  intro P X Y T G s E hx hm hg he hgood hT hlarge
  have hP : T ≤ q*D*P.card := by
    apply Nat.le_of_mul_le_mul_left _ hT
    calc
      T*T ≤ q*E.card := by rwa [sq] at hlarge
      _ ≤ q*(X.card*P.card) := Nat.mul_le_mul_left _ ((card_le_card he).trans_eq (card_product ..))
      _ ≤ q*(D*T*P.card) := by gcongr
      _ = T*(q*D*P.card) := by ring
  have h₃ : X.card ≤ A*P.card := by
    apply (hx.trans (Nat.mul_le_mul_left D hP)).trans
    rw [show D*(q*D*P.card) = q*D^2*P.card by ring]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have h₄ : (tickets T G).card ≤ A*P.card := by
    apply ((tickets_card hg).trans (Nat.mul_le_mul_right _ hP)).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  refine ⟨hP,fun B hp => h hp h₃ (valid _ s) he ?_
    (((card_le_card (image_mono _ hgood)).trans (frame_dictionary ..)).trans h₄)⟩
  calc
    P.card^2 ≤ (D*T)^2 := Nat.pow_le_pow_left hm _
    _ ≤ D^2*(q*E.card) := by rw [mul_pow];gcongr
    _ = q*D^2*E.card := by ring
    _ ≤ A*E.card := Nat.mul_le_mul_right _ (Nat.le_add_right ..)

variable {E E' : Finset (ℂ × ℂ)} {x y d : ℂ} {H K T C : ℕ}

/-- The packet at x and its translate at y use the same integer slots.
All the translated pairs are observations, with a common step h at a
positive fraction of the centers. -/
def Coupled (E : Finset (ℂ × ℂ)) (H K T C : ℕ) (x y : ℂ) : Prop :=
  ∃ h : ℂ, h ≠ 0 ∧ Packet (parallel E (y-x)) H K h x ∧
    T ≤ C*(centersOf (parallel E (y-x)) H K h).card

theorem parallel_mono (he : E ⊆ E') : parallel E d ⊆ parallel E' d :=
  image_mono _ (filter_subset_filter _ he)

theorem Coupled.mono (h : Coupled E H K T C x y) (he : E ⊆ E')
    {S : ℕ} (hs : S ≤ T) : Coupled E' H K S C x y := by
  obtain ⟨d,hd,h,hm⟩ := h
  exact ⟨d,hd,h.mono (parallel_mono he),hs.trans
    (hm.trans (Nat.mul_le_mul_left _ (card_le_card (centers_mono (parallel_mono he)))))⟩

theorem Coupled.neighbors (h : Coupled E H K T C x y) :
    ∃ d : ℂ, d ≠ 0 ∧ ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p+q ≤ H ∧
      (x-p • d,y-p • d) ∈ E ∧ (x+q • d,y+q • d) ∈ E := by
  obtain ⟨d,hd,h,_⟩ := h
  obtain ⟨p,q,hp,hq,hr,hl,hu⟩ := h.neighbors
  refine ⟨d,hd,p,q,hp,hq,hr,?_,?_⟩
  · rw [show y-p • d=x-p • d+(y-x) by abel]
    exact mem_parallel.mp hl
  rw [show y+q • d=x+q • d+(y-x) by abel]
  exact mem_parallel.mp hu

open Filter

theorem coupled_large (q K D : ℕ) :
    ∃ H C : ℕ, 0 < C ∧ ∀ L : ℕ, ∀ᶠ T : ℕ in atTop, ∀ {P X Y : Finset ℂ} {B : ℕ}
      {G : ℕ → Finset ℂ} {s : ℂ → ℂ} {E : Finset (ℂ × ℂ)},
      X.card ≤ D*T → P.card ≤ D*T → (∀ i < T, (G i).card ≤ K) →
      E ⊆ X ×ˢ P → E ⊆ goodFrames Y (tickets T G) s → T^2 ≤ q*E.card →
      (LineBound X B ∨ LineBound P B) → C*B < T →
      ∃ e ∈ E, Coupled E H L T C e.1 e.2 := by
  obtain ⟨c,_,h⟩ := either_large q K D
  let C := q*D*c + q*D*c*(16*c)+1
  refine ⟨width c,C,Nat.succ_pos _,?_⟩
  intro L
  filter_upwards [eventually_gt_atTop (q*D*c*minimumSize c L)] with T hT
  intro P X Y B G s E hx hp hg he hf hm hl hb
  have ht := (Nat.zero_le _).trans_lt hT
  obtain ⟨hn,hi⟩ := h hx hp hg he hf ht hm
  rcases hi B hl with hi | ⟨d,A,ha,hu,hq⟩
  · apply (hb.not_ge _).elim
    apply (hn.trans (Nat.mul_le_mul_left _ hi)).trans
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold C;omega)
  have hA : T ≤ q*D*c*A.card := by
    rw [mul_assoc]
    exact hn.trans (Nat.mul_le_mul_left _ hu)
  have hv : minimumSize c L < A.card :=
    Nat.lt_of_mul_lt_mul_left (hT.trans_le hA)
  obtain ⟨u,hu',hc⟩ := energy_packets hv hq
  have hC : T ≤ C*(centersOf A (width c) L u).card := by
    apply (hA.trans (Nat.mul_le_mul_left _ hc)).trans
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold C;omega)
  obtain ⟨x,hx'⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (ht.trans_le hC))
  obtain ⟨ha',hw⟩ := mem_filter.mp hx'
  refine ⟨(x,x+d),mem_parallel.mp (ha ha'),u,hu',?_⟩
  dsimp only
  rw [add_sub_cancel_left]
  exact ⟨hw.mono ha,hC.trans (Nat.mul_le_mul_left _ (card_le_card (centers_mono ha)))⟩

end Directions.BandGap.Lift.Rich
