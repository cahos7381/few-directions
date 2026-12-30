/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowMatch

/-!
# Only a bounded number of outer layers can affect the answer
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


variable {M₀ M₁ : Mask} {p v b₀ : Address} {e L₀ : ℕ}

def outside (k L₀ e : ℕ) := e<L₀ ∨ 2*k<e+L₀

def rim (M₀ : Mask) (k L₀ : ℕ) : Mask :=
  M₀.filter (fun p => p.1<L₀ ∨ k<p.1+L₀)

def edge (M₀ : Mask) (k L₀ : ℕ) : Mask :=
  (labelsOf (rim M₀ k L₀)).filter (fun p => outside k L₀ p.1)

def core (h k L₀ : ℕ) : Mask := Icc L₀ (2*k-L₀) ×ˢ Directions.roots h

theorem edge_mem (hs : M₀⊆board h k) :
    p∈edge M₀ k L₀ ↔ p∈labelsOf M₀ ∧ outside k L₀ p.1 := by
  constructor
  · intro hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact ⟨labels_mono (filter_subset ..) hp,he⟩
  rintro ⟨hp,he⟩
  refine mem_filter.mpr ⟨?_,he⟩
  obtain ⟨u,hu,v,hv,hn,rfl⟩ := labels_mem.mp hp
  have := (board_mem.mp (hs hu)).1
  have := (board_mem.mp (hs hv)).1
  simp only [outside,combine] at he
  exact labels_mem.mpr ⟨u,mem_filter.mpr ⟨hu,by omega⟩,v,mem_filter.mpr ⟨hv,by omega⟩,hn,rfl⟩

theorem core_mem (hl : L₀≤k) :
    p∈core h k L₀ ↔ ¬outside k L₀ p.1 ∧ p.2∈Directions.roots h := by
  simp only [core,mem_product,mem_Icc,outside]
  exact and_congr_left' (by omega)

theorem split_labels (hh : 0<h) (hs : M₀⊆board h k)
    (hl : L₀+1=2*r) (hk : L₀≤k) (hd : (board h k \ M₀).card<r*h) :
    labelsOf M₀=edge M₀ k L₀ ∪ core h k L₀ := by
  ext p
  rw [mem_union,edge_mem hs,core_mem hk]
  constructor
  · intro hp
    by_cases he : outside k L₀ p.1
    · exact .inl ⟨hp,he⟩
    exact .inr ⟨he,(board_mem.mp (labels_board hh hs hp)).2⟩
  rintro (⟨hp,_⟩|⟨he,hp⟩)
  · exact hp
  unfold outside at he
  exact match_full hh hp (by omega : 2*r≤p.1+1) (by omega : p.1+2*r≤2*k+1) hd

theorem count_labels (hh : 0<h) (hs : M₀⊆board h k)
    (hl : L₀+1=2*r) (hk : L₀≤k) (hd : (board h k \ M₀).card<r*h) :
    (labelsOf M₀).card=(edge M₀ k L₀).card+(2*(k-L₀)+1)*h := by
  have he : Disjoint (edge M₀ k L₀) (core h k L₀) :=
    disjoint_left.mpr fun _ hx hy => ((core_mem hk).mp hy).1 ((edge_mem hs).mp hx).2
  rw [split_labels hh hs hl hk hd,card_union_of_disjoint he,core,card_product,
    Nat.card_Icc,card_roots hh,show 2*k-L₀+1-L₀=2*(k-L₀)+1 by omega]

def rounds (h s : ℕ) :=
  if 3≤s then 1 else if 3≤h+s then 2 else if 3≤2*h+s then 3 else 4

def depth (h s : ℕ) := 2*rounds h s-1

theorem depth_add : depth h s + 1=2*rounds h s := by
  unfold depth rounds
  split_ifs <;> omega

theorem depth_le : depth h s≤7 := by
  unfold depth rounds
  split_ifs <;> omega

theorem sufficient (hh : 0<h) (hd : d+s≤h+2) : d<rounds h s*h := by
  unfold rounds
  split_ifs <;> omega

/-- The test reads the total population and at most seven layers at either end. -/
def Boundary (M₀ : Mask) (h k s : ℕ) : Prop :=
  depth h s≤k ∧ (board h k \ M₀).card+s≤h+2 ∧
    (edge M₀ k (depth h s)).card+(2*(k-depth h s)+1)*h+s=2*M₀.card

theorem boundary_iff (hh : 0<h) (hs : M₀⊆board h k)
    (hk : depth h s≤k) (hd : (board h k \ M₀).card+s≤h+2) :
    Boundary M₀ h k s ↔ (labelsOf M₀).card+s=2*M₀.card := by
  rw [count_labels hh hs depth_add hk (sufficient hh hd)]
  exact ⟨fun h => h.2.2,fun h => ⟨hk,hd,h⟩⟩

end Directions.BandGap.Lift.Drop.Gram.Window
