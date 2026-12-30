module

public import Lift30.Background.Results.JamisonCloseSharp

/-!
# Every terminal projected layer is full or has a full predecessor
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


theorem Pair.shadow_sub (f : Pair S r d δ) : shadow S d⊆roots (2*r) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact f.label (f.sub hx)

theorem Pair.signs (f : Pair S r d δ) (he : v^2=1) : v∈shadow S d := by
  rcases sq_eq_one_iff.mp he with rfl|rfl
  · exact mem_image.mpr ⟨_,f.one,one_pow _⟩
  exact mem_image.mpr ⟨_,f.anti,f.odd.neg_one_pow⟩

theorem Pair.previous (f : Pair S r d δ) (hw : w∈roots (2*r))
    (hv : v∈breaks (shadow S d) w) (he : v^2=1) : v/w∈choices S d := by
  obtain ⟨hm,ho⟩ := mem_breaks.mp hv
  have hx : v*w∈sides r := sides_mem.mpr
    ⟨mul_mem_roots (by have := f.width;omega) (f.shadow_sub hm) hw,fun h => ho (f.signs h)⟩
  have ha := (f.slice.pick _ hx).resolve_left (fun h => ho (mem_sdiff.mp h).1)
  have hi : v⁻¹=v := by rcases sq_eq_one_iff.mp he with rfl|rfl <;> simp
  rwa [mul_inv,hi,←div_eq_mul_inv] at ha

def sink (T : Finset ℂ) (w x : ℂ) := if x∈breaks T w then x else x*w

def attached (S : Finset ℂ) (d : ℕ) (g v : ℂ) :=
  (breaks S g).filter fun x => sink (shadow S d) (g^d) (x^d)=v

theorem Pair.full_exit (f : Pair S r d δ) (hv : v∈breaks (shadow S d) (g^d))
    (he : v^2≠1) : d≤(attached S d g v).card := by
  have hc : v∈choices S d := choices_mem.mpr ⟨mem_image.mp (mem_breaks.mp hv).1,he⟩
  refine (f.loaded hc).ge.trans (card_le_card ?_)
  intro x hx
  obtain ⟨ha,hb⟩ := mem_loadAt.mp hx
  have ho : x*g∉S := fun h => (mem_breaks.mp hv).2 (mem_image.mpr
    ⟨_,h,by rw [mul_pow,hb]⟩)
  exact mem_filter.mpr ⟨mem_breaks.mpr ⟨ha,ho⟩,by simp [hb,sink,hv]⟩

end Turn.Rim

end Directions
