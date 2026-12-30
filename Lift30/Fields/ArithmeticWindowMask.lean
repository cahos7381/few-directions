/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowGlobal

/-!
# A finite model for all three conics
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


abbrev Address := ℕ × ℂ
abbrev Mask := Finset Address

variable {M₀ M₁ : Mask} {p v b₀ : Address} {e L₀ : ℕ}

def board (h k : ℕ) : Mask := range (k+1) ×ˢ Directions.roots h

theorem board_mem : p∈board h k ↔ p.1≤k ∧ p.2∈Directions.roots h := by
  simp [board]

theorem board_card (hh : 0<h) : (board h k).card=(k+1)*h := by
  rw [board,card_product,card_range,card_roots hh]

def combine (p v : Address) : Address := (p.1+v.1,p.2*v.2)

def labelsOf (M₀ : Mask) : Mask := M₀.offDiag.image (fun p => combine p.1 p.2)

theorem labels_mem :
    p∈labelsOf M₀ ↔ ∃ a∈M₀, ∃ b∈M₀, a≠b ∧ combine a b=p := by
  simp only [labelsOf,mem_image,Prod.exists,mem_offDiag]
  grind

theorem labels_mono (hs : M₀⊆M₁) : labelsOf M₀ ⊆ labelsOf M₁ := by
  intro v hv
  obtain ⟨a,ha,b,hb,hn,rfl⟩ := labels_mem.mp hv
  exact labels_mem.mpr ⟨a,hs ha,b,hs hb,hn,rfl⟩

theorem label_root (hh : 0<h) (hz : z∈Directions.roots h) (hw : w∈Directions.roots h) :
    z*w∈Directions.roots h := by
  rw [mem_roots hh,mul_pow,(mem_roots hh).mp hz,(mem_roots hh).mp hw,one_mul]

theorem ratio_root (hh : 0<h) (hz : z∈Directions.roots h) (hw : w∈Directions.roots h) :
    z/w∈Directions.roots h := by
  rw [mem_roots hh,div_pow,(mem_roots hh).mp hz,(mem_roots hh).mp hw,div_one]

theorem labels_board (hh : 0<h) (hs : M₀⊆board h k) : labelsOf M₀⊆board h (2*k) := by
  intro p hp
  obtain ⟨v,hv,b,hb,_,rfl⟩ := labels_mem.mp hp
  obtain ⟨hv',hv⟩ := board_mem.mp (hs hv)
  obtain ⟨hb',hb⟩ := board_mem.mp (hs hb)
  exact board_mem.mpr ⟨by simp only [combine];omega,label_root hh hv hb⟩

theorem root_nz (hh : 0<h) (hz : z∈Directions.roots h) : z≠0 :=
  unit_ne (roots_unit hh hz)

end Directions.BandGap.Lift.Drop.Gram.Window
