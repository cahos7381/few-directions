module

public import Addenda.Incidence.TripleStep

/-!
# The linear coefficient belongs to a fixed finite list
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark}

/-- In the smaller band the remaining uncertainty is bounded, once b is
fixed. The equation also constrains the parity of b. -/
def lowList (a f : ℕ) : Prop :=
  ∃ b r : ℕ, b ≤ 9 ∧ b%2 = a%2 ∧ r ≤ 10^63 ∧
    8*f + 2*(b+1)*a = a^2 + b^2 + 2*b + 8*r

/-- In the larger band the linear coefficient encodes divisibility by
three, plus the combined deficits of the two chord matchings. -/
def highList (a f : ℕ) : Prop :=
  ∃ k t i j : ℕ, k ≤ 11 ∧ t ≤ 1 ∧ i ≤ 30080 ∧ j ≤ 14113776 ∧
    24*f + (12*k+18)*a + i = 6*a^2 + 32*t*a + j

theorem square_formula {a s b : ℕ} (he : 2*s+b=a) :
    8*s.choose 2 + 2*(b+1)*a = a^2 + b^2 + 2*b := by
  subst a
  have := Numeric.choose s
  nlinarith

theorem lower_list (p : Hidden.Pair O A u h) (hm : (lines O).card ≤ 2*O.card)
    (ha : 7 ≤ A.card) (hp : code u ∉ roots h) : lowList A.card (count O 6) := by
  obtain ⟨hs,_,ht,hb,hi⟩ := budget p hm
  rw [ite_eq_right hp] at hi
  have q := as_pair p
  let b := A.card - 2*(diameters A).card
  have he := square_formula (show 2*(diameters A).card+b=A.card by unfold b;omega)
  refine ⟨b,(remainder A u).card,by unfold b;omega,by unfold b;omega,
    (Atoms.absolute q ha p.pos p.even p.poly.sub hp).2,?_⟩
  rw [q.new_axis ha (out_pair p) p.pos p.even p.poly.sub hp]
  omega

theorem linear_high {a f s r j b d l e t : ℕ}
    (hs : 2*s+b=a) (hr : 2*r+d=a) (hj : 4*j+l=a)
    (hl : l ≤ 32) (hd : b+d ≤ 22) (ht : t ≤ 1)
    (hf : f+j = s.choose 2 + r.choose 2 + e)
    (he₁ : 4*t*a ≤ 3*e + 3760) (he₂ : 3*e ≤ 4*t*a + 1764000) :
    highList a f := by
  let k := (b+d)/2
  have hk : b+d=2*k := by unfold k;omega
  have h₁ := square_formula hs
  have h₂ := square_formula hr
  have hh : 24*f + (12*k+18)*a = 6*a^2 + 3*(b^2+d^2+2*(b+d)+2*l) + 24*e := by
    linear_combination 3*h₁ + 3*h₂ + 24*hf - 6*hj - 6*a*hk
  have hu : b^2+d^2 ≤ 484 := by nlinarith [Nat.pow_le_pow_left hd 2]
  have hq : 32*t*a=8*(4*t*a) := by ring
  refine ⟨k,t,32*t*a-24*e,3*(b^2+d^2+2*(b+d)+2*l)+(24*e-32*t*a),by omega,ht,?_,?_,?_⟩ <;>
    omega


theorem tight (g : Grid O A u h) (ha : h ≤ A.card+20) :
    ∃ t : ℕ, t ≤ 1 ∧ 4*t*A.card ≤ 3*(remainder A u).card + 3760 ∧
      3*(remainder A u).card ≤ 4*t*A.card + 1764000 := by
  by_cases ht : 3 ∣ h
  · obtain ⟨hh,hb⟩ := g.bound ht
    obtain ⟨hw,hr⟩ := g.rest
    exact ⟨1,by decide,by omega,by omega⟩
  rw [g.pair.no_remainder (by have := g.large;omega) g.pos g.sub g.old
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr ht),card_empty]
  exact ⟨0,by decide,by simp,by simp⟩

theorem upper_list (p : Hidden.Pair O A u h) (hm : (lines O).card ≤ 2*O.card)
    (ha : 7 ≤ A.card) (hp : code u ∈ roots h) : highList A.card (count O 6) := by
  obtain ⟨hs,ht,hl,hb,hi⟩ := budget p hm
  have q := as_pair p
  have g : Grid O A u h := ⟨q,ha,p.pos,p.even,p.poly.sub,hp⟩
  obtain ⟨t,ht',h₁,h₂⟩ := tight g (by omega)
  have hr := edge_defect p.pos p.even p.poly.sub hp
  have hd := edge_cap q.zero (code u)
  have hw := edge_defect p.pos p.even ((core_sub A).trans p.poly.sub) hp
  rw [core_size q.zero,←q.overlap_card] at hw
  have := q.overlap_cap
  exact linear_high (b := A.card-2*(diameters A).card) (d := A.card-2*(edges A (code u)).card)
    (l := A.card-4*(overlap A (code u)).card) (by omega) (by omega) (by omega)
    (by omega) (by omega) ht' (q.decompose ha (out_pair p)) h₁ h₂

theorem linear_list (he : twoAway O) (hg : General O) (hs : A ⊆ O) (hq : OnConic A)
    (hA : O.card ≤ A.card+2) (hn : 55002 ≤ O.card) (hm : (lines O).card ≤ 2*O.card) :
    lowList (O.card-2) (count O 6) ∨ highList (O.card-2) (count O 6) := by
  obtain ⟨F,B,u,h,p⟩ := normalize he hg hs hq hA hn (by omega)
  have hB := p.card
  rw [card_image_of_injective _ F.injective] at hB
  have hf : (lines (O.image F)).card ≤ 2*(O.image F).card := by
    rwa [card_lines_affine,card_image_of_injective _ F.injective]
  rw [show O.card-2=B.card by omega,←count_affine (F := F)]
  by_cases hp : code u ∈ roots h
  · exact Or.inr (upper_list p hf (by omega) hp)
  exact Or.inl (lower_list p hf (by omega) hp)

end Triple

end Trace

end Directions
