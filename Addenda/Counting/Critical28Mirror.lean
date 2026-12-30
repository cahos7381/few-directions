module

public import Addenda.Counting.Critical28Capacity
public import Addenda.Counting.Corona28ReflectionNode

/-!
# Recording the reflection bit under every cut
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {D : Finset ℂ} {g : ℕ}

variable {e i l : ℕ} {o f : Bool}

def mirror (T : Finset ℂ) : Bool := decide (Reflected T)

theorem mirror_yes : mirror T=true ↔ Reflected T := by simp [mirror]

theorem mirror_no : mirror T=false ↔ ¬Reflected T := by simp [mirror]

theorem mirror_hole (hf : Punctured T k) (hk : 0<k) : mirror T=true := by
  obtain ⟨a,ha,rfl⟩ := hf
  apply mirror_yes.mpr
  apply Reflected.rotate _ (unit_ne ha)
  have hx := double_root hk (Phase.target_pow hk)
  exact ⟨_,pow_ne_zero 2 (unit_ne (roots_unit (by omega) hx)),flip_hole hk hx⟩

theorem mirror_long (f : LongTest T k) (ht : UnitSet T) (hw : 2*k=T.card+1) :
    mirror T=true := by
  obtain ⟨x,hx,v,hv,hd,he⟩ := f
  obtain ⟨a,ha,hx'⟩ := square_root (ht _ hx)
  rw [←hx'] at he
  have hu := ratio_unit ht _ hv
  have s := solution_arc ha hu (fun i hi hj => hd _ hi (by omega)) (by omega : 0<k) he
  have hc : (shift a (arc v k)).card=k := by have := s.width;omega
  exact mirror_yes.mpr (reflected_support s (long_reflected
    ⟨a,v,ha,hu,by rwa [hc],by rw [hc]⟩))

theorem Node.mirror_run (s : Node T h z) (ht : UnitSet T) (hc : ArcTest (proj h T) z) :
    mirror T=false := mirror_no.mpr (s.arc_asymmetric ht hc)

theorem Node.mirror_full (s : Node T h z) (ht : UnitSet T) (hc : Whole T h z) :
    mirror T=mirror (slice h T z) := by
  simp only [mirror,s.whole_symmetric ht hc]


end Critical

end Bands
end Directions
