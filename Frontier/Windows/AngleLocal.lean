/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleRanks

/-!
# Localization in a physical rank strip with an ambient dictionary
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

open Dilations Sift Escape28.Clock LineBound

def start (P : Finset ℂ) (S k : ℕ) (x : ℂ) := (place P (k*S) x).toNat/S

def key (P : Finset ℂ) (S : ℕ) (e : ℂ × ℂ) :=
  let k := tick P e.1 e.2/S
  (k,start P S k e.1)

theorem key_mem (hc : Rank.Projection.Clean P) (h : Short P K e) (S : ℕ) :
    key P S e ∈ bins (lines P).card S ×ˢ bins P.card S := by
  refine mem_product.mpr ⟨short_bin h S,mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
  have hp := SpanCount.slot_range hc ((tick P e.1 e.2/S)*S) (mem_offDiag.mp h.1).1
  exact Nat.div_le_div_right (Int.toNat_le.mpr hp.2.le)

def box (P : Finset ℂ) (S C k b : ℕ) :=
  P.filter fun z => place P (k*S) z ∈
    Icc (↑(b*S) - ↑(2*C*S) : ℤ) (↑(b*S+S) + ↑(2*C*S)-1)

theorem box_size (hc : Rank.Projection.Clean P) (S C k b : ℕ) :
    (box P S C k b).card ≤ (4*C+1)*S := by
  let T := Icc (↑(b*S) - ↑(2*C*S) : ℤ) (↑(b*S+S) + ↑(2*C*S)-1)
  have h : (box P S C k b).card ≤ T.card :=
    card_le_card_of_injOn (place P (k*S)) (fun _ h => (mem_filter.mp h).2)
      ((SpanCount.order_inj hc _).mono (fun _ h => (mem_filter.mp h).1))
  apply h.trans
  unfold T
  rw [Int.card_Icc,add_mul,one_mul,mul_assoc,mul_assoc]
  omega

theorem boxed (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (h : e ∈ P.offDiag) (hk : key P S e = (k,b))
    (h₁ : ¬Heavy P S C e) (h₂ : ¬Heavy P S C e.swap) :
    e ∈ box P S C k b ×ˢ box P S C k b := by
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp h
  obtain ⟨ht,hb⟩ := Prod.mk.inj hk
  rw [ht] at hb
  have h₀ := (SpanCount.slot_range hc (k*S) hx).1
  have hd := abs_le.mp (distance hc hs h ht h₁ h₂)
  have hr := (block_iff hs).mp hb
  rw [add_mul,one_mul] at hr
  refine mem_product.mpr ⟨mem_filter.mpr ⟨hx,mem_Icc.mpr ?_⟩,mem_filter.mpr ⟨hy,mem_Icc.mpr ?_⟩⟩ <;>
    constructor <;> omega

theorem ambient_tickets (q K D : ℕ) :
    ∃ M : ℕ, ∀ {P Y : Finset ℂ} {B T : ℕ} {G : ℕ → Finset ℂ}
      {f : ℂ → ℂ} {E : Finset (ℂ × ℂ)},
      LineBound Y B → q*(B+1)^M < T → Y.card ≤ D*T → (∀ i < T, (G i).card ≤ K) →
      E ⊆ Y ×ˢ Y → E ⊆ goodFrames P (tickets T G) f → q*E.card < T^2 := by
  obtain ⟨M,h⟩ := Rich.power_sparse (q*D^2) (q*K^5)
  refine ⟨M,?_⟩
  intro P Y B T G f E hp ht hn hg hs he
  have h₀ : E.card ≤ Y.card^2 := (card_le_card hs).trans_eq (by rw [card_product,sq])
  by_contra! hlarge
  have hj : T ≤ q*Y.card := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [mul_pow]
    exact hlarge.trans (Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) _) h₀)
  have hn' : (B+1)^M < Y.card :=
    lt_of_not_ge (fun h' => ht.not_ge (hj.trans (Nat.mul_le_mul_left q h')))
  have hd := (card_le_card (image_mono (view (signed f)) he)).trans (Rich.frame_dictionary ..)
  have h' := h hp hn' (valid _ f) hs (hd.trans ((tickets_card hg).trans
    ((Nat.mul_le_mul_right _ hj).trans_eq (show q*Y.card*K^5=q*K^5*Y.card by ring))))
  have hk : Y.card^2 ≤ D^2*T^2 :=
    (Nat.pow_le_pow_left hn 2).trans_eq (by rw [mul_pow])
  exact h'.not_ge (hk.trans ((Nat.mul_le_mul_left (D^2) hlarge).trans_eq (by ring)))

end Directions.BandGap.Lift.Angles
