module

public import Directions.Classification.Escape28Rare

/-!
# Packing the crowded codes with a polynomial initial angular scale
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P T : Finset ℂ} {B q t δ : ℝ} {a Q j b : ℕ}

def tooth (q : ℝ) (k : ℕ) := q^(4*(k+1))
def depth (a j : ℕ) := 4*a*(6*(4*a)*j)
def aperture (q : ℝ) (a j : ℕ) := tooth q (depth a j)

theorem tooth_ratio (hq : 0 < q) (k : ℕ) : tooth q (k+1)/q^4 = tooth q k := by
  unfold tooth
  rw [show 4*(k+1+1) = 4*(k+1)+4 by omega,pow_add]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hq.ne')

theorem tooth_size (hq : 0 < q) (hu : 16*q ≤ 1) (k : ℕ) : Size q (tooth q k) := by
  have hs : tooth q k ≤ q^2 :=
    pow_le_pow_of_le_one hq.le (by linarith) (by omega)
  exact ⟨hq,hu,pow_pos hq _,by nlinarith,hs⟩

theorem density_price (hb : 0 < b) (hQ : Q = 2^j) (hj : 0 < j)
    (hm : (codes P).card ≤ 2*P.card) :
    ((codes P).card:ℝ) ≤ (1+(b:ℝ)⁻¹)^(6*b*j) * ((P.card:ℝ)/(Q:ℝ)^5) := by
  have hw : 2 ≤ Q := by rw [hQ]; exact Nat.one_lt_two_pow hj.ne'
  have hq : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hr : (Q:ℝ)^6 ≤ (1+(b:ℝ)⁻¹)^(6*b*j) := by
    rw [show 6*b*j=b*(j*6) by ring,pow_mul _ b]
    have hQ' : (Q:ℝ) = 2^j := by exact_mod_cast hQ
    rw [hQ',← pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (growth_unit hb) _
  apply le_trans _ (mul_le_mul_of_nonneg_right hr (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hm' : ((codes P).card:ℝ) ≤ (Q:ℝ)*P.card := by
    exact_mod_cast hm.trans (Nat.mul_le_mul_right _ hw)
  exact (mul_le_mul_of_nonneg_right hm' (by positivity)).trans_eq (by ring)

theorem pack_rich (hs : Slack P B a q) (hq : 0 < q) (hu : 16*q ≤ 1)
    (hQ : Q = 2^j) (hj : 0 < j) (ha : a ≤ Q) (hn : Q^6 ≤ P.card) :
    ∃ t T, Size q t ∧ T ⊆ codes P ∧ BandGap.Apart T (t/q^2) ∧
      (∀ d ∈ T, a ≤ (node (codes P) (t/q^2) d).card) ∧
      a*(richCodes P (aperture q a j) Q \ caps (codes P) T t).card ≤ P.card := by
  let W := richCodes P (aperture q a j) Q
  let b := 4*a
  let L := 6*b*j
  let H := b*L
  let ρ := 1+(b:ℝ)⁻¹
  let k := (P.card:ℝ)/(Q:ℝ)^5
  let v := sizeAt (codes P) (tooth q)
  have h₀ : 0 < a := lt_of_lt_of_le (by decide) hs.two
  have hb : 0 < b := by unfold b; positivity
  have hL : 0 < L := by unfold L; positivity
  have hH : 0 < H := by unfold H; positivity
  have hQ' : (0:ℝ) < Q := by exact_mod_cast h₀.trans_le ha
  have hρ : 1 < ρ := lt_add_of_pos_right _ (by positivity)
  have hk : (a:ℝ) ≤ k := by
    rw [show k = _ from rfl,le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right (Q^5) ha).trans
      ((show Q*Q^5=Q^6 by ring).le.trans hn)
  have hk' : 0 < k := (show (0:ℝ)<a by positivity).trans_le hk
  have hv (d) : Antitone (v d) :=
    size_anti _ (fun _ _ h => pow_le_pow_of_le_one hq.le (by linarith : q ≤ 1) (by omega)) d
  have hstart (d) (_ : d ∈ W) : v d 0 ≤ ρ^L*k :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (density_price hb hQ hj hs.cap)
  have hstop (d) (hd : d ∈ W) : k ≤ v d H := by
    apply (div_le_iff₀ (by positivity : 0 < (Q:ℝ)^5)).mpr
    rw [mul_comm]
    change (P.card:ℝ) ≤ (Q:ℝ)^5*((node (codes P) (aperture q a j) d).card:ℝ)
    exact_mod_cast (mem_filter.mp hd).2
  obtain ⟨i,hi,hmiss⟩ := poor_pick W v hH hρ hk' (fun d _ => hv d) hstart hstop
  let t := tooth q (i+1)
  let A := W \ poor W v ρ i
  have hA : A ⊆ W := sdiff_subset
  have hW : W ⊆ codes P := filter_subset _ _
  have ht := tooth_size hq hu (i+1)
  have h₁ : t ≤ t/q^2 := by have := ht.scale; unfold t; linarith [ht.start]
  have h₂ : 2*(t/q^2) ≤ t/q^4 := by
    have hp : 0 < t := ht.start
    field_simp
    nlinarith
  have hg (d) (hd : d ∈ A) :
      ((node (codes P) (t/q^4) d).card:ℝ) ≤ (1+(b:ℝ)⁻¹)*(node (codes P) t d).card := by
    obtain ⟨hw,hbad⟩ := mem_sdiff.mp hd
    unfold t
    rw [tooth_ratio hq]
    exact le_of_not_gt fun he => hbad (mem_filter.mpr ⟨hw,he⟩)
  obtain ⟨T,hT,hsep,hloss⟩ := tighten (hA.trans hW) ht.start h₁ h₂ hb hg
  refine ⟨t,T,ht,hT.trans (hA.trans hW),hsep,?_,?_⟩
  · intro d hd
    have hl := hk.trans ((hstop d (hA (hT hd))).trans (hv d (Nat.succ_le_of_lt hi)))
    exact (Nat.cast_le.mp hl).trans (card_le_card (node_mono _ _ h₁))
  · have hsub : W \ caps (codes P) T t ⊆ poor W v ρ i ∪ (A \ caps (codes P) T t) := by
      intro d hd
      obtain ⟨hw,hc⟩ := mem_sdiff.mp hd
      exact mem_union.mpr ((em _).imp_right fun h => mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw,h⟩,hc⟩)
    have hbad : (poor W v ρ i).card*b ≤ W.card :=
      Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; exact hmiss) hL
    have hc := (card_le_card hsub).trans (card_union_le ..)
    change a*(W \ caps (codes P) T t).card ≤ _
    unfold b at hloss hbad
    linarith only [Nat.mul_le_mul_left a hc,hbad,hloss,card_le_card hW,hs.cap]

end Directions.BandGap.Escape28
