/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoBlock

/-!
# Finite exclusion using the two observer costs
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Shelves

def leftDensity (d : ℕ) := 2*(2*(2*(2*d)))
def rareCost (d : ℕ) := 4*(2*(2*d))
def testCost (d : ℕ) := 4*(2*(2*(2*d)))
def inverseCost (D d : ℕ) := 2*sampleSize D (leftDensity d)
def budget (K d : ℕ) := 2*width (control K d)+1

theorem exclude (hc : Rank.Projection.Clean P) (hb : Block P X Y E F K)
    (hn : (lines P).card ≤ D*P.card) (hd : Dense P d F) (hK : 0 < K)
    (hJ : rareCost d*(lit P J m).card ≤ P.card^2)
    (hP : rareCost d*(packets P l l (B-1)).card ≤ P.card^2)
    (hL : testCost d*(F.filter (onLine P X B A (charge K (control K d) M) k)).card ≤ P.card^2)
    (hR : testCost d*(F.filter (catches P X B (width (control K d)*T+L)
      (charge K (control K d) T) b W)).card ≤ P.card^2)
    (hw : Windows P E (width (control K d)*T) (screenCost D (leftDensity d) (control K d)) H L b)
    (hv : Inverse (budget K d) (inverseCost D d) (H*width (control K d)) I J W m T)
    (hi : 0 < I) (hr : 4*I*budget K d ≤ R) (ht : 4*I*k ≤ T)
    (hB : 0 < B) (hl : 2*(width (control K d)*T)+L ≤ l) (hk : 6 ≤ k) (hk' : k^2 ≤ b)
    (ha : Depths D K d R A M) (hT : T ≤ P.card) (h₂ : M*k ∣ T) : False := by
  have hk₀ : 0 < k := by omega
  have ht₀ := (show 0 < 4*I*k by positivity).trans_le ht
  have hA := Nat.mul_pos ha.pos hk₀
  have hm := hA.trans_le (Nat.mul_le_mul_right _ ha.tall)
  obtain ⟨G,hg,hg',h₁⟩ := hd.calm hc hm ht₀ hb.short hK
  obtain ⟨V,hV,hV',h₃⟩ := hg'.stock hc (fun _ h => hb.short _ (hg h)) hn ha hk₀
    ((Nat.le_of_dvd ht₀ h₂).trans hT)
  obtain ⟨U,hU,hU',h₄⟩ := hV'.select (Saves.reverse hJ V) (Saves.outside hP V)
  have hs : U ⊆ F := hU.trans (hV.trans hg)
  obtain ⟨Z,hZ,hZ',h₅⟩ := hU'.select ((Saves.avoids hL).mono hs) ((Saves.avoids hR).mono hs)
  apply no_dense hc hb hn hg h₁ (hZ.trans (hU.trans hV)) hZ' _ (hw.restrict hb.chosen)
    hv hi hr ht hB hl hk hk' hA hm hT ha.nested h₂
  intro e he
  obtain ⟨h₆,h₇⟩ := h₄ _ (hZ he)
  obtain ⟨h₈,h₉⟩ := h₅ _ he
  exact ⟨⟨h₆,h₇,h₈,h₉⟩,h₃ _ (hU (hZ he))⟩

theorem tests_bound {ι : Type*} (V : Finset ι) (Q : ι → ℂ × ℂ → Prop)
    (h : ∀ v ∈ V, (V.card+1)*q*(F.filter (Q v)).card ≤ P.card^2) :
    q*(F.filter fun e => ∃ v ∈ V, Q v e).card ≤ P.card^2 := by
  let Z (v) := F.filter (Q v)
  have hh : (F.filter fun e => ∃ v ∈ V, Q v e) ⊆ V.biUnion Z := by
    intro e he
    obtain ⟨he,v,hv,hm⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨he,hm⟩⟩
  have hu := (card_le_card hh).trans card_biUnion_le
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos V.card)
  rw [←mul_assoc]
  apply (Nat.mul_le_mul_left _ hu).trans
  rw [mul_sum]
  exact (sum_le_sum h).trans ((le_of_eq (by rw [sum_const,smul_eq_mul] :
    ∑ _ ∈ V, P.card^2 = V.card*P.card^2)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

section

variable {Pn Xn Yn : ℕ → Finset ℂ} {En Fn : ℕ → Finset (ℂ × ℂ)}
  {Bn ln : ℕ → ℕ}

theorem Colors.catches (h : Colors Pn Xn Yn En Fn Bn K d)
    (L W q c : ℕ) (hc : 0 < c) :
    ∀ᶠ b in atTop, ∀ᶠ n in atTop, q*((Fn n).filter
      (TwoObserver.catches (Pn n) (Xn n) (Bn n) L c b W)).card ≤ (Pn n).card^2 := by
  let V := Icc 1 L ×ˢ ratioList W
  let a := (V.card+1)*q
  let Q (b n : ℕ) (v : ℕ × ℝ) := inRatio (Pn n) (Xn n) (Bn n) v.1 c b v.2
  have ht : ∀ᶠ b in atTop, ∀ᶠ n in atTop, ∀ v ∈ V, a*((Fn n).filter (Q b n v)).card ≤
      (Pn n).card^2 := by
    simp only [eventually_all_finset]
    intro v hv
    obtain ⟨ha,hv'⟩ := mem_product.mp hv
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hv'
    exact h.ratios _ c a (mem_Icc.mp ha).1 hc _ h₁ h₂
  filter_upwards [ht] with b hb
  filter_upwards [hb] with n hn
  apply le_trans _ (tests_bound V (Q b n) hn)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro e he
  obtain ⟨he,A,hA,α,hα,h⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,(A,α),mem_product.mpr ⟨hA,hα⟩,h⟩

end

end Directions.BandGap.Lift.TwoObserver
