module

public import Directions.Conic.WireRepeat
public import Directions.Occupancy.SweepFamily

/-!
# Endpoint columns in a horizontal sweep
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


structure Board (P : Finset ℂ) where
  read : ℕ → ℂ
  nd : Monotone fun j => (read j).re
  col : ℂ → ℕ
  bound : ∀ x∈P, col x<P.card
  right : ∀ x∈P, read (col x)=x

theorem Regular.board (hP : Regular P) : Nonempty (Board P) := by
  obtain ⟨F,hf,_,he⟩ := schedule hP.sep
  have h (x) (hx : x∈P) : ∃ j : ℕ, j<P.card ∧ F j=x := by
    rw [←he] at hx
    obtain ⟨j,hj,hx⟩ := mem_image.mp hx
    exact ⟨j,mem_range.mp hj,hx⟩
  choose! g hg hh using h
  exact ⟨F,hf,g,hg,hh⟩

theorem link_pair (hP : Regular P) (hv : v₀∈sites U) :
    (link v₀).1∈P ∧ (link v₀).2∈P := by
  have ha := (slot_iff.mp hv).2
  exact ⟨(contact hP hv).snd, v₀.1.full.sub ((v₀.1.distinct hP).mem (v₀.2+8) (by omega))⟩

namespace Board
variable (G : Board P)

def source (v : Slot P r) := G.col (link v).1
def target (v : Slot P r) := G.col (link v).2
def atCol (a : Path P r) (i : ℕ) := G.col (a.Q (i+7))
def frame (U : Finset (Path P r)) : Frame U :=
  ⟨fun _ => 1,fun a i => a.f.height (G.read i).re,fun i => Real.exp (G.read i).im⟩

theorem frame_mass (U : Finset (Path P r)) : (G.frame U).mass=U.card := by
  simp [Frame.mass,frame]

theorem stable (U : Finset (Path P r)) : (G.frame U).Stable P.card 78 :=
  fun _ _ _ _ => Branch.stable _ _ G.nd _

theorem inj (hx : x∈P) (hy : y∈P) (he : G.col x=G.col y) : x=y :=
  (G.right x hx).symm.trans ((congrArg G.read he).trans (G.right y hy))

theorem less (hx : x∈P) (hy : y∈P) (he : x.re<y.re) : G.col x<G.col y := by
  by_contra! hh
  have hh' : (G.read (G.col y)).re≤(G.read (G.col x)).re := G.nd hh
  rw [G.right y hy,G.right x hx] at hh'
  exact he.not_ge hh'

theorem endpoint (hP : Regular P) (a : Path P r) (hi : i≤r) :
    G.atCol a i<P.card ∧ G.read (G.atCol a i)=a.Q (i+7) := by
  have h := a.full.sub ((a.distinct hP).mem (i+7) (by omega))
  exact ⟨G.bound _ h,G.right _ h⟩

theorem source_eq (v : Slot P r) : G.source v=G.atCol v.1 v.2 := rfl

theorem target_eq (v : Slot P r) : G.target v=G.atCol v.1 (v.2+1) := by
  simp only [target,atCol,link,Path.ends,Nat.add_assoc]

theorem through (hP : Regular P) (U : Finset (Path P r)) (a : Path P r) (hi : i≤r) :
    (G.frame U).h a (G.atCol a i)=(G.frame U).y (G.atCol a i) := by
  change a.f.height _ = Real.exp _
  rw [(G.endpoint hP a hi).2]
  exact a.follow.hit (i+7) (by omega)

theorem walk (hP : Regular P) (a : Path P r) :
    (∀ i j, i<j → j≤r → G.atCol a i<G.atCol a j) ∨
    (∀ i j, i<j → j≤r → G.atCol a j<G.atCol a i) := by
  have hh (i) (hi : i≤r) := a.full.sub ((a.distinct hP).mem (i+7) (by omega))
  rcases a.runs with h|h
  · exact .inl fun i j hij hj => G.less (hh i (by omega)) (hh _ hj)
      (h (i+7) (j+7) (by omega) (by omega))
  exact .inr fun i j hij hj => G.less (hh _ hj) (hh i (by omega))
    (neg_lt_neg_iff.mp (h (i+7) (j+7) (by omega) (by omega)))

end Board

end Wiring

end Directions
