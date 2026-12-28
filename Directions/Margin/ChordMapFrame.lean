module

public import Directions.Margin.ChordMapPatterns

/-!
# Common data in circular normal coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum
variable {η : ℝ} {N k : ℕ}

structure Form (P : Finset ℂ) (m : ℕ) : Prop where
  lower : P.card ≤ m
  small : m ≤ P.card + 1 → P ⊆ roots m
  layers : ∃ (G : Finset ℂ) (h : ℕ), 0 < h ∧ (∀ z ∈ G, ‖z‖ = 1) ∧ G.card ≤ 2 ∧
    P ⊆ insert 0 (G * roots h)
  number : (lengths P).card = m/2 + if 0 ∈ P then 1 else 0

theorem Form.unit (hf : Form P m) (hx : x ∈ P) (hn : x ≠ 0) : ‖x‖ = 1 := by
  obtain ⟨G,h,hh,hu,_,hs⟩ := hf.layers
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp ((mem_insert.mp (hs hx)).resolve_left hn)
  simp [hu a ha,roots_unit hh hb]

theorem roots_size (m : ℕ) : (roots m).card = m := by
  rcases m.eq_zero_or_pos with rfl|hm
  · simp [roots]
  exact card_roots hm

theorem two_layers_sub (g : ℂ) (h : ℕ) :
    layers g h 2 ⊆ ({1,g} : Finset ℂ) * roots h := by
  intro z hz
  obtain ⟨i,hi,x,hx,rfl⟩ := mem_layers.mp hz
  exact mem_mul.mpr ⟨g^i,by rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp,
    x,hx,rfl⟩

theorem two_layer_size (hs : P ⊆ layers g h 2) : P.card ≤ 2*h := by
  have hh := (card_le_card (hs.trans (two_layers_sub g h))).trans card_mul_le
  rw [roots_size] at hh
  exact hh.trans (Nat.mul_le_mul_right h card_le_two)

theorem regular_form (hs : P ⊆ roots m) (hm : 5*m ≤ 8*P.card) (hn : 2000 ≤ P.card) :
    Form P m := by
  have hl := card_le_card hs
  rw [roots_size] at hl
  have hp : 0 < m := by omega
  have hz : 0 ∉ P := fun h => unit_ne (roots_unit hp (hs h)) rfl
  refine ⟨hl,fun _ => hs,⟨{1},m,hp,by simp,by simp,?_⟩,by simp [hz,lengths_roots hs hm hn]⟩
  intro x hx
  exact mem_insert_of_mem (mem_mul.mpr ⟨1,by simp,x,hs hx,one_mul x⟩)

theorem circular_form (hs : P ⊆ layers g h 2) (hg : ‖g‖ = 1)
    (hd : Shapes.Distinct (g^h) 4) (hm : 5*(3*h) ≤ 8*P.card) (hn : 2000 ≤ P.card) :
    Form P (3*h) := by
  have ht := two_layer_size hs
  have hh : 0 < h := by omega
  have hz : 0 ∉ P := fun h => unit_ne (layers_unit hh hg _ (hs h)) rfl
  refine ⟨by omega,fun h => by omega,⟨{1,g},_,hh,by simp [hg],card_le_two,?_⟩,?_⟩
  · exact fun _ hx => mem_insert_of_mem (two_layers_sub g h (hs hx))
  simp [hz,lengths_layers hs hg hd hm hn hh]

end Chord

end Directions
