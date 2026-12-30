/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichFamily

/-!
# Extracting a bounded set of scales or a large collinear subfamily
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Motion Quotients

variable {G A₀ H : Finset Motion}

def fewScales (G : Finset Motion) (n C : ℕ) :=
  ∃ F ⊆ G, n ≤ C*F.card ∧ (F.image scale).card ≤ C

theorem fewScales.weaken (h : fewScales A₀ n C) (hs : A₀ ⊆ G)
    (hn : M ≤ K*n) (hc : C ≤ L) (hk : K*C ≤ L) : fewScales G M L := by
  obtain ⟨F,hf,hg,ht⟩ := h
  refine ⟨F,hf.trans hs,hn.trans ?_,ht.trans hc⟩
  exact (Nat.mul_le_mul_left _ hg).trans (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ hk)

theorem compress (K : ℕ) (hk : 0 < K) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P : Finset ℂ} {B : ℕ} {G : Finset Motion},
      LineBound P B → Set.InjOn offset ↑G → G.image offset ⊆ P → 0 < G.card →
      (G/G).card ≤ K*G.card →
      fewScales G G.card C ∨ G.card ≤ C*B := by
  let d := (2*K*K)^7*(2*K)
  have hd : 0 < d := by unfold d;positivity
  refine ⟨2*K+cut d+2*K*(6*d*d),by positivity,?_⟩
  intro P B G hl hi hp hn hc
  obtain ⟨H,hs,he,a,_,ha⟩ := control hn hc
  let F := slice G H a
  have hf : F ⊆ G := filter_subset ..
  have ht := ha.trans (Nat.mul_le_mul_left _ (slice_card G H a))
  have hh : H.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le ht))
  have h₁ (r : ℕ) (hr : r ≤ 7) : (H^r).card ≤ d*H.card := by
    apply (he r).trans
    unfold d
    rw [mul_assoc ((2*K*K)^7)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity : 0 < 2*K*K) hr) ht
  rcases scales_or_lines (F := F) (a := a) hs hh hd (h₁ 7 le_rfl) (h₁ 5 (by decide))
    (fun _ h => (mem_filter.mp h).2) (hi.mono (coe_subset.mpr hf))
    ((image_mono _ hf).trans hp) hl with h|h
  · exact Or.inl ⟨F,hf,ha.trans (Nat.mul_le_mul_right _ (by omega)),h.trans (by omega)⟩
  right
  change G.card ≤ 2*K*F.card at ha
  linarith only [ha,Nat.mul_le_mul_left (2*K) h,Nat.zero_le (K*B),Nat.zero_le (cut d*B)]

theorem coarsen (K : ℕ) (hk : 0 < K) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P : Finset ℂ} {B : ℕ} {G S : Finset Motion},
      LineBound P B → Set.InjOn offset ↑G → G.image offset ⊆ P → 0 < G.card →
      G.card^2 ≤ K*∑ x ∈ G, (nbr G S x).card → S.card ≤ K*G.card →
      fewScales G G.card C ∨ G.card ≤ C*B := by
  obtain ⟨c,hc,h⟩ := compress (4096*K^10) (by positivity)
  refine ⟨c+4*K*c,by positivity,?_⟩
  intro P B G S hl hi hp hn he ht
  obtain ⟨A,hA,ha,hg⟩ := extract hn he ht
  rcases h hl (hi.mono (coe_subset.mpr hA)) ((image_mono _ hA).trans hp)
    (Nat.pos_of_mul_pos_left (hn.trans_le ha)) hg with h'|h'
  · exact Or.inl (h'.weaken hA ha (by omega) (by omega))
  right
  linarith only [ha,Nat.mul_le_mul_left (4*K) h',Nat.zero_le (c*B)]

theorem slice_rich (K L : ℕ) (hk : 0 < K) (hu : 0 < L) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P U : Finset ℂ} {B : ℕ} {G : Finset Motion},
      LineBound P B → Set.InjOn offset ↑G → G.image offset ⊆ P →
      P.card ≤ K*G.card → U.card ≤ L*P.card →
      (∀ g ∈ G, P.card ≤ K*(domain P U g).card) →
      fewScales G P.card C ∨ P.card ≤ C*B := by
  let t := 2*(K^2*L)
  have ht : 0 < t := by unfold t;positivity
  let d := t+290*t^3*K
  have hd : 0 < d := by unfold d;positivity
  obtain ⟨c,hc,h⟩ := coarsen d hd
  refine ⟨6*t+c+K*c,by positivity,?_⟩
  intro P U B G hl hi hp hn hv hh
  rcases Nat.eq_zero_or_pos P.card with hz|hz
  · exact Or.inr (hz.le.trans (Nat.zero_le _))
  by_cases he : 6*t ≤ P.card
  · have hm := mass hz hv hh
    change G.card^2 ≤ t*∑ x ∈ G, (nbr G (family P G t) x).card at hm
    have hu' := (family_bound P G ht he).trans (Nat.mul_le_mul_left _ hn)
    rw [←mul_assoc] at hu'
    rcases h hl hi hp (Nat.pos_of_mul_pos_left (hz.trans_le hn))
      (hm.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      (hu'.trans (Nat.mul_le_mul_right G.card (Nat.le_add_left _ _))) with h'|h'
    · exact Or.inl (h'.weaken (Subset.refl _) hn (by omega) (by omega))
    right
    linarith only [hn,Nat.mul_le_mul_left K h',Nat.zero_le ((6*t+c)*B)]
  right
  exact (le_of_not_ge he).trans ((show 6*t ≤ 6*t+c+K*c by omega).trans
    (Nat.le_mul_of_pos_right _ (line_positive (card_pos.mp hz) hl)))

end Directions.BandGap.Lift.Rich
