module

public import Directions.Conic.WireRetain

/-!
# Edges passing near a target rank at an intermediate column
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {T : ℕ} {U : Finset (Path P r)} {a₀ a₁ : Path P r}
variable {v₀ v₁ : Slot P r} {D Z : Finset (Slot P r)} {L : ℕ}

namespace Board
variable (G : Board P)

def rankAt (U : Finset (Path P r)) (i : ℕ) :=
  (G.frame U).below i ((G.frame U).y i)

def near (U : Finset (Path P r)) (T i : ℕ) :=
  (range P.card).filter fun j => Sweep.gap (G.rankAt U i) (G.rankAt U j) ≤ 2000*T^2

def visits (x y t : ℕ) := x<t ∧ t≤y ∨ y≤t ∧ t<x

def stretch (U : Finset (Path P r)) (T i j : ℕ) :=
  (G.near U T i).filter (visits i j)

def traffic (U : Finset (Path P r)) (T : ℕ) (v : Slot P r) :=
  G.stretch U T (G.source v) (G.target v)

theorem distance (hP : Regular P) (hv : v₀∈G.keep U T) :
    G.target v₀∈G.near U T (G.source v₀) := by
  obtain ⟨hs,hc⟩ := G.good hv
  have hi := (slot_iff.mp hs).2
  have ha := G.at_intermediate ((G.frame U).low v₀.1) v₀ (G.target v₀)
    (by rcases le_total (G.source v₀) (G.target v₀) with h|h
        · exact .inl ⟨h,le_rfl⟩
        exact .inr ⟨le_rfl,h⟩)
  have hm : G.motion ((G.frame U).low v₀.1) v₀ ≤ 2000*T^2 := by unfold change at hc;omega
  replace ha := ha.trans hm
  rw [source_eq,target_eq,Frame.low,Frame.low,G.through hP U _ hi.le,
    G.through hP U _ (by omega : v₀.2+1≤r)] at ha
  rw [source_eq,target_eq]
  exact mem_filter.mpr ⟨mem_range.mpr (G.endpoint hP v₀.1 (by omega : v₀.2+1≤r)).1,ha⟩

theorem narrow (hP : Regular P) (hv : v₀∈G.keep U T) (ht : i∈G.traffic U T v₀) :
    G.rankAt U i ≤ (G.frame U).low v₀.1 i + 4000*T^2 ∧
    (G.frame U).high v₀.1 i ≤ G.rankAt U i + 6000*T^2 := by
  obtain ⟨hs,hc⟩ := G.good hv
  have hi := (slot_iff.mp hs).2
  obtain ⟨hn,h⟩ := mem_filter.mp ht
  have he := (mem_filter.mp hn).2
  have hp : G.source v₀ ≤ i ∧ i≤G.target v₀ ∨ G.target v₀ ≤ i ∧ i≤G.source v₀ := by
    unfold visits at h;omega
  have hl := G.at_intermediate ((G.frame U).low v₀.1) v₀ _ hp
  have hu := G.at_intermediate ((G.frame U).high v₀.1) v₀ _ hp
  have hh := (G.frame U).balance (G.source v₀)
  have hy : (G.frame U).h v₀.1 (G.source v₀)=(G.frame U).y (G.source v₀) :=
    G.through hP _ _ hi.le
  have h₁ : (G.frame U).low v₀.1 (G.source v₀) = G.rankAt U (G.source v₀) := by
    rw [Frame.low,hy];rfl
  have h₂ : (G.frame U).high v₀.1 (G.source v₀) = G.rankAt U (G.source v₀)+G.ties U v₀ := by
    rw [Frame.high,hy,Frame.atMost,←hh,Nat.add_sub_cancel];rfl
  rw [h₁] at hl
  rw [h₂] at hu
  unfold change at hc
  unfold Sweep.gap at he hl hu
  omega

end Board

namespace Board
variable (G : Board P)

theorem at_most_one (hP : Regular P) (hv : v₀∈sites U) (hw : v₁∈sites U)
    (ha : visits (G.source v₀) (G.target v₀) i)
    (hb : visits (G.source v₁) (G.target v₁) i) (he : v₀.1=v₁.1) : v₀=v₁ := by
  have hi := (slot_iff.mp hv).2
  have hj := (slot_iff.mp hw).2
  rw [source_eq,target_eq,he] at ha
  rw [source_eq,target_eq] at hb
  apply Prod.ext he
  unfold visits at ha hb
  have hf (f : ℕ → ℕ) (h : ∀ j k, j<k → k≤r → f j<f k) (j k : ℕ)
      (hk : k≤r) (he : j≤k) : f j≤f k := by
    rcases he.eq_or_lt with e|e
    · rw [e]
    exact (h _ _ e hk).le
  rcases G.walk hP v₁.1 with h|h
  · have h₁ := h v₀.2 (v₀.2+1) (by omega) hi
    have h₂ := h v₁.2 (v₁.2+1) (by omega) hj
    rcases lt_trichotomy v₀.2 v₁.2 with ht|ht|ht
    · have := hf _ h (v₀.2+1) _ hj.le ht;omega
    · exact ht
    have := hf _ h (v₁.2+1) _ hi.le ht;omega
  have h₁ := h v₀.2 (v₀.2+1) (by omega) hi
  have h₂ := h v₁.2 (v₁.2+1) (by omega) hj
  rcases lt_trichotomy v₀.2 v₁.2 with ht|ht|ht
  · have hh : G.atCol v₁.1 v₁.2 ≤ G.atCol v₁.1 (v₀.2+1) := by
      rcases (show v₀.2+1≤v₁.2 from ht).eq_or_lt with e|e
      · rw [e]
      exact (h _ _ e hj.le).le
    omega
  · exact ht
  have hh : G.atCol v₁.1 v₀.2 ≤ G.atCol v₁.1 (v₁.2+1) := by
    rcases (show v₁.2+1≤v₀.2 from ht).eq_or_lt with e|e
    · rw [e]
    exact (h _ _ e hi.le).le
  omega

theorem column_bound (hP : Regular P) (U : Finset (Path P r)) (ht : 0<T) (i : ℕ) :
    ((G.keep U T).filter fun v => i∈G.traffic U T v).card ≤ 24000*T^2 := by
  let D := (G.keep U T).filter fun v => i∈G.traffic U T v
  let F := D.image Prod.fst
  have he (v) (hv : v∈D) := (G.good (mem_filter.mp hv).1).1
  have hin : Set.InjOn (fun v : Slot P r => v.1) ↑D := by
    intro v hv w hw hh
    exact G.at_most_one hP (he v hv) (he w hw)
      (mem_filter.mp (mem_filter.mp hv).2).2 (mem_filter.mp (mem_filter.mp hw).2).2 hh
  have hu : F⊆U := image_subset_iff.mpr fun v hv => (slot_iff.mp (he _ hv)).1
  let K := 6000*T^2
  let b := G.rankAt U i / K
  have hl : b*K≤G.rankAt U i := Nat.div_mul_le_self ..
  have hh : G.rankAt U i < b*K+K := Nat.lt_div_mul_add (by unfold K;positivity)
  have hk : F.card≤4*K := by
    have ha (a) (ha : a∈F) :
        b*K≤(G.frame U).low a i+K ∧ (G.frame U).high a i≤b*K+3*K := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      obtain ⟨hv,hi⟩ := mem_filter.mp hv
      have := G.narrow hP hv hi
      unfold K at *
      omega
    simpa [frame] using (G.frame U).between hu (fun a h => (ha a h).1) (fun a h => (ha a h).2)
  unfold F at hk
  rw [card_image_of_injOn hin] at hk
  exact hk.trans_eq (by unfold K;ring)

end Board

end Wiring

end Directions
