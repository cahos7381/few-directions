module

public import Directions.Conic.WirePaint

/-!
# Orienting a window by the change in projected gaps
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
variable {F G H D E : ℕ → ℝ} {α β γ δ u₁ u₂ : ℝ}
variable {Q R : ℕ → ℂ} {L J : ℂ → ℝ} {θ : Shade} {side : Bool}

def Rises (F : ℕ → ℝ) := ∀ i j, i≤j → j≤192 → F i≤F j
def Falls (F : ℕ → ℝ) := ∀ i j, i≤j → j≤192 → F j≤F i
def Steady (F : ℕ → ℝ) := Rises F ∨ Falls F

def reverseBlock {α : Type*} (Q : ℕ → α) (i : ℕ) := Q (193-i)

theorem flip_gap (F : ℕ → ℝ) (hi : i≤192) :
    dif (reverseBlock F) i= -dif F (192-i) := by
  simp only [dif,reverseBlock,show 193-(i+1)=192-i by omega,show 192-i+1=193-i by omega]
  ring

theorem Steady.rev (h : Steady (dif F)) : Steady (dif (reverseBlock F)) := by
  rcases h with h|h
  · left
    intro i j hij hj
    rw [flip_gap _ (i:=i) (by omega),flip_gap _ hj]
    exact neg_le_neg (h _ _ (by omega) (by omega))
  right
  intro i j hij hj
  rw [flip_gap _ (i:=i) (by omega),flip_gap _ hj]
  exact neg_le_neg (h _ _ (by omega) (by omega))

theorem Law.rev (h : Law Q 192 α) : Law (reverseBlock Q) 192 α := by
  intro a b i hi
  change dif (reverseBlock (proj a b ∘ Q)) i + dif (reverseBlock (proj a b ∘ Q)) (i+2) =
    α*dif (reverseBlock (proj a b ∘ Q)) (i+1)
  rw [flip_gap _ (by omega),flip_gap _ hi,flip_gap _ (by omega)]
  have he := (h a b).turn i hi
  dsimp at he
  linarith only [he]

theorem Distinct.rev (h : Distinct X Q 193) : Distinct X (reverseBlock Q) 193 :=
  ⟨fun i _ => h.mem (193-i) (by omega),fun i hi j hj he => by
    have := h.sep (193-i) (by omega) (193-j) (by omega) he
    omega⟩

theorem choose_grade (hf : Climbs F) (hg : Climbs G) (hr : Rec (dif F) α 192)
    (hr' : Rec (dif G) α 192) (hu : dif F 96=1) (hu' : dif G 96=1)
    (h : Rises (dif F)) (h' : Steady (dif G)) :
    ∃ θ, Graded (rightSeq F) (leftSeq F) (rightSeq G) (leftSeq G) α θ := by
  have ha := hf.wings hr hu
  have hb := hg.wings hr' hu'
  have hd : α ≤ 2*rightSeq F 1 := by
    have he : leftSeq F 1≤rightSeq F 1 := h 95 97 (by decide) (by decide)
    linarith only [ha.fused,he]
  have hs : leftSeq F 7≤1 := (h 89 96 (by decide) (by decide)).trans_eq hu
  rcases le_or_gt α 3 with he|he
  · exact ⟨.slow,ha,hb,hd,fun _ => he,fun hn => (hn rfl).elim,by simp,by simp⟩
  rcases h' with hl|hl
  · exact ⟨.same,ha,hb,hd,by simp,fun _ => ⟨he.le,hs⟩,
      fun _ => (hl 89 96 (by decide) (by decide)).trans_eq hu',by simp⟩
  exact ⟨.opposite,ha,hb,hd,by simp,fun _ => ⟨he.le,hs⟩,by simp,
    fun _ => hb.right.shrinks he.le
      (fun i j hij hj => hl (96+i) (96+j) (by omega) (by omega))⟩

end Wiring

end Directions
