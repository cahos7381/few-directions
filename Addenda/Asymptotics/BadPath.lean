module

public import Addenda.Asymptotics.BadWalk

/-!
# Five steps suffice for the weighted identity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

theorem ratios {F : Frame} (g : Ref h K p Y v) (hf : F.charts Y v)
    (q : Packet X p r W) (hx : X ⊆ roots h) (hr : r ∈ roots h)
    (hk : covers k (6*Y.card)) (hi : a ∈ marks X) (hj : b ∈ marks X) :
    (F.site r b / F.site r a)^k ∈ F.cube 5 k := by
  have hc : cuts X Y r v k := fun _ hs hn ht => link_cut g q hs hn ht hx hr hk
  exact Frame.between g hf hx hr hc hi hj (by rw [mark_size];have := q.size;omega)

end Tangencies

end Trace

end Directions
