module

public import Directions.Margin.Mantle27TorusRow

/-!
# Signed coincidences over one or two first-coordinate squares
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable {Q : Quad} {S : Finset (ℂ × ℂ)} {h : ℕ} {x y z t u v g : ℂ}

def axisSet (Q : Quad) (S : Finset (ℂ × ℂ)) :=
  S.filter (fun p => Q.Holds p.1 (-p.2))

def bothSet (Q : Quad) (S : Finset (ℂ × ℂ)) :=
  S.filter (fun p => Q.Holds (-p.1) (-p.2))

def cleanSet (Q : Quad) (S : Finset (ℂ × ℂ)) :=
  S \ (Q.axisSet S ∪ Q.bothSet S)

theorem clean_strong (Q : Quad) (S : Finset (ℂ × ℂ)) : Q.Strong (Q.cleanSet S) := by
  intro p hp s hs h'
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  rcases hs with rfl|rfl
  · rw [one_mul] at h'
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hp,h'⟩))
  rw [neg_one_mul] at h'
  exact hn (mem_union_right _ (mem_filter.mpr ⟨hp,h'⟩))

theorem clean_price (Q : Quad) (S : Finset (ℂ × ℂ)) :
    S.card ≤ (Q.cleanSet S).card + (Q.axisSet S).card + (Q.bothSet S).card := by
  have hu : Q.axisSet S ∪ Q.bothSet S ⊆ S := union_subset (filter_subset ..) (filter_subset ..)
  rw [cleanSet,card_sdiff_of_subset hu]
  have := card_union_le (Q.axisSet S) (Q.bothSet S)
  omega

namespace Row

variable (r : Q.Row S h u v)

include r

theorem both_square (p) (hp : p ∈ Q.bothSet S) (q) (hq : q ∈ Q.bothSet S) :
    p.1^2=q.1^2 ∨ p.1^2=(q.1⁻¹)^2 := by
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  exact joint_values (r.xn p hp) (r.xn q hq) (r.yn p hp) (r.yn q hq)
    (r.law p hp) hp' (r.law q hq) hq'

theorem both_card (hn : ¬Q.Aligned h v) : (Q.bothSet S).card ≤ 4 := by
  rcases (Q.bothSet S).eq_empty_or_nonempty with he|⟨q,hq⟩
  · simp [he]
  have hi := r.x_inj hn
  have hj : Set.InjOn Prod.fst (Q.bothSet S : Set (ℂ × ℂ)) :=
    fun _ hp _ hq => hi (mem_filter.mp hp).1 (mem_filter.mp hq).1
  rw [← card_image_of_injOn hj]
  have hs : (Q.bothSet S).image Prod.fst ⊆ {q.1,-q.1,q.1⁻¹,-q.1⁻¹} := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    simp only [mem_insert,mem_singleton]
    rcases r.both_square p hp q hq with h|h
    · exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).imp_right .inl
    exact .inr (.inr (sq_eq_sq_iff_eq_or_eq_neg.mp h))
  exact (card_le_card hs).trans (card_le_four ..)

theorem no_inverse (hu : u^(4*h) ≠ 1) (p) (hp : p ∈ S) (q) (hq : q ∈ S) :
    p.1^2 ≠ (q.1⁻¹)^2 := by
  intro he
  apply hu
  have hv := congrArg (fun x : ℂ => x^h) he
  simp only [pow_right_comm _ 2 h,inv_pow,r.xp p hp,r.xp q hq] at hv
  rw [mul_comm 4 h,pow_mul,show 4=2*2 by decide,pow_mul,sq ((u^h)^2)]
  calc
    _ = ((u^h)^2)⁻¹*(u^h)^2 := congrArg (fun z : ℂ => z*(u^h)^2) hv
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (unit_ne r.xnorm)))

end Row

end Dyadic.Quad

end Directions.Biquad
