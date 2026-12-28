module

public import Directions.Classification.Escape28Witness

/-!
# Counting all repeated labels of the near-pair rows

The two endpoints of a near pair need not form a matching across rows.
The witness book works for an arbitrary choice of one partner per row.
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28
open Sift Wiring.Sectors

variable {P T A : Finset ℂ} {q t : ℝ} {K b U : ℕ} {x y z d : ℂ}
variable {s : ℂ → ℂ} {Q : Finset Five} {E : Finset (ℂ × ℂ)}

def light (P T : Finset ℂ) (q t : ℝ) (K : ℕ) :=
  T.filter fun d => (node (codes P) (t/q^2) d).card ≤ K

def library (P T : Finset ℂ) (q t : ℝ) (K : ℕ) :=
  (light P T q t K).biUnion fun d => words (node (codes P) (t/q^2) d)

theorem library_size (ht : T ⊆ codes P) (hm : (lines P).card ≤ 2*P.card) (q t : ℝ) (K : ℕ) :
    (library P T q t K).card ≤ 2*K^5*P.card := by
  have hl : (light P T q t K).card ≤ 2*P.card :=
    ((card_filter_le T _).trans (card_le_card ht)).trans (by rwa [← card_lines])
  unfold library
  apply card_biUnion_le.trans
  refine (sum_le_card_nsmul _ _ (K^5) ?_).trans ?_
  · intro d hd
    rw [words_card]
    exact Nat.pow_le_pow_left (mem_filter.mp hd).2 _
  · rw [smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hl).trans_eq (by ring)

def records (P : Finset ℂ) (Q : Finset Five) (s : ℂ → ℂ) (K : ℕ) :=
  frames P Q s ∪ nearby P Q s K

def recordLimit (b K : ℕ) :=
  max (viewLimit (b*(1+K^2)) (2*K^5)) (pairLimit (b*(1+K^2)) (2*K^5))

theorem records_size (hg : General P) (hp : 0 < P.card)
    (hm : (lines P).card ≤ 2*P.card) (hc : ¬ Chief P 2)
    (hQ : Q.card ≤ 2*K^5*P.card) (hn : recordLimit b K ≤ P.card) (s : ℂ → ℂ) :
    b*(records P Q s K).card ≤ P.card^2 := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  have hf := frames_few hg h₁ hQ s
  have ha := nearby_card hg hp hm hc h₂ hQ s K
  have hu : (records P Q s K).card ≤ (frames P Q s).card + (nearby P Q s K).card :=
    card_union_le _ _
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 1+K^2)
  linarith only [hf,ha,Nat.mul_le_mul_left (b*(1+K^2)) hu]

def row (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (x : ℂ) := P.filter fun y => (x,y) ∈ E

theorem sum_rows (A P : Finset ℂ) (E : Finset (ℂ × ℂ)) :
    (∑ x ∈ A, (row P E x).card) ≤ E.card := by
  have h : ((A ×ˢ P).filter fun v => v ∈ E) ⊆ E := fun _ hv => (mem_filter.mp hv).2
  apply le_trans _ (card_le_card h)
  unfold row
  simp_rw [count_one,sum_product]
  exact le_rfl

theorem remote (x : ℂ) (P : Finset ℂ) (hq : 0 < q) :
    x ∉ P \ node P q x := fun hx => (mem_sdiff.mp hx).2
      (mem_node.mpr ⟨(mem_sdiff.mp hx).1,by simpa using hq.le⟩)

theorem remote_dist (hz : z ∈ P \ node P q x) : q ≤ ‖z-x‖ := by
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  have hh : q < dist x z := lt_of_not_ge fun he => hn (mem_node.mpr ⟨hz,he⟩)
  rw [dist_comm,dist_eq_norm] at hh
  exact hh.le

theorem one_row (hg : General P) (h : Size q t)
    (hx : x ∈ P) (hm : s x ∈ P) (hne : x ≠ s x) (hs : ‖s x-x‖ ≤ t^2)
    (he : ∀ z ∈ P \ node P q x, (x,z) ∉ E →
      fan x z ∈ caps (codes P) (light P T q t K) t) :
    2*P.card ≤ (codes P).card + (node P q x).card + (node P q (s x)).card +
      (row P E x).card + (row P (records P (library P T q t K) s K) x).card := by
  let Y := P \ node P q (s x)
  let Z := (P \ node P q x) \ row P E x
  have hy : Y ⊆ P := sdiff_subset
  have hz : Z ⊆ P := sdiff_subset.trans sdiff_subset
  have hys := remote (s x) P h.pos
  have hzx : x ∉ Z := fun hh => remote x P h.pos (mem_sdiff.mp hh).1
  have hf : Z.image (fan x) ⊆ codes P := by
    apply image_subset_iff.mpr
    intro z h'
    exact code_sub_mem (hz h') hx (fun h => hzx (h ▸ h'))
  obtain ⟨W,hW,hw,hh⟩ := overlap (hg.fan_injective hm hy hys)
    (fun y h => code_sub_mem (hy h) hm (fun he => hys (Eq.subst (motive := fun y => y ∈ Y) he h))) hf
  rw [card_image_of_injOn (hg.fan_injective hx hz hzx)] at hw
  have hrec : W ⊆ row P (records P (library P T q t K) s K) x := by
    intro y hwy
    have hY := hW hwy
    obtain ⟨z,hZ,heq⟩ := mem_image.mp (hh _ hwy)
    obtain ⟨hz',hen⟩ := mem_sdiff.mp hZ
    obtain ⟨d,hd,hcode⟩ := mem_biUnion.mp
      (he z hz' (fun h => hen (mem_filter.mpr ⟨hz hZ,h⟩)))
    have w : Witness P q t d x y z s := ⟨hg,h,hx,hy hY,hz hZ,hm,hne,hs,
      remote_dist hz',remote_dist hY,hcode,heq⟩
    exact mem_filter.mpr ⟨hy hY,w.enter
      (fun _ hv => mem_biUnion.mpr ⟨d,hd,hv⟩) (mem_filter.mp hd).2⟩
  have h₁ : P.card ≤ Y.card + (node P q (s x)).card := card_le_card_sdiff_add_card ..
  have h₂ : P.card ≤ (P \ node P q x).card + (node P q x).card := card_le_card_sdiff_add_card ..
  have h₃ : (P \ node P q x).card ≤ Z.card + (row P E x).card := card_le_card_sdiff_add_card ..
  have h₄ := card_le_card hrec
  omega

theorem all_rows (hg : General P) (h : Size q t) (ha : A ⊆ P)
    (hu : ∀ x ∈ P, (node P q x).card ≤ U)
    (hs : ∀ x ∈ A, s x ∈ P ∧ x ≠ s x ∧ ‖s x-x‖ ≤ t^2)
    (he : ∀ x ∈ A, ∀ z ∈ P \ node P q x, (x,z) ∉ E →
      fan x z ∈ caps (codes P) (light P T q t K) t) :
    A.card*(2*P.card) ≤ A.card*((codes P).card+2*U) + E.card +
      (records P (library P T q t K) s K).card := by
  let V := records P (library P T q t K) s K
  have hh : ∀ x ∈ A, 2*P.card ≤ (codes P).card + 2*U + (row P E x).card + (row P V x).card := by
    intro x hx
    obtain ⟨hm,hne,hc⟩ := hs x hx
    exact (one_row hg h (ha hx) hm hne hc (he x hx)).trans
      (by have := hu _ hm; have := hu _ (ha hx); unfold V; omega)
  have hc := sum_le_sum hh
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at hc
  exact hc.trans (Nat.add_le_add (Nat.add_le_add_left (sum_rows A P E) _) (sum_rows A P V))

end Directions.BandGap.Escape28
