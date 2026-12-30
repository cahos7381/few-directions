module

public import Lift30.Background.Supports.StretchCount

/-!
# A quantitative improvement even away from exact equality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q u' v' : G}
def bonus (n d k : ℕ) := min (2*d) (2*d+2-2*(n-(2*d+2+k)).choose 2)

theorem Focus.sizes (f : Focus A k c) :
    (endpoints A c).card=2*lost A+2 ∧
    (single A c).card+(2*lost A+2+k)=A.card := by
  have hc := f.central
  unfold excess at hc
  have hd := f.loss
  have ht := single_card A c
  rw [paired_card,f.full] at ht
  omega

theorem Focus.estimate (f : Focus A k c) (hn : (A/A).card≤N) :
    A.card^2+2+(2*lost A+2) ≤
      N+k+3*A.card+2*lost A*(lost A+k+1)+2*(restricted (single A c)).card := by
  obtain ⟨x,hx,-⟩ := mem_restricted.mp f.live
  have h := refined ⟨x,hx⟩ f.quota hn
  have hh := f.count
  rw [f.sizes.1] at hh
  omega

theorem improve (ha : A.Nonempty) (hk : (torsion A).card≤k) (hn : (A/A).card≤N) :
    A.card^2+2+bonus A.card (lost A) k ≤
      N+k+3*A.card+2*lost A*(lost A+k+1) := by
  by_cases h : Near A k N
  · obtain ⟨c,f⟩ := h.focus ha hk hn
    have hh := f.estimate hn
    have ht := loss_spec (single A c)
    have hs := f.sizes.2
    rw [bonus,show A.card-(2*lost A+2+k)=(single A c).card by omega]
    have := bound ha hk
    omega
  unfold Near at h
  unfold bonus
  omega

theorem bonus_full {d : ℕ} (hs : n≤2*d+4+k) : bonus n d k=2*d := by
  have h := Nat.choose_le_choose 2 (show n-(2*d+2+k)≤2 by omega)
  rw [Nat.choose_self] at h
  unfold bonus
  omega

theorem narrow (ha : A.Nonempty) (hk : (torsion A).card≤k) (hn : (A/A).card≤N)
    (hs : A.card≤2*lost A+4+k) :
    A.card^2+2≤N+k+3*A.card+2*lost A*(lost A+k) := by
  have h := improve ha hk hn
  rw [bonus_full hs,mul_add (2*lost A) (lost A+k),mul_one] at h
  omega

end Pressure

end Directions
