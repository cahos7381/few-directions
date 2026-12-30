/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowScale
public import Lift30.Thresholds.WindowSnug

/-!
# Grouping synchronized exchanges by the sum of two ranks
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.SpanCount

open Wiring Wiring.Sectors Observers Rank.Projection
variable {P X A Y U V W : Finset ℂ} {x y z p q : ℂ}
  {B D i j t r s K H L M k u : ℕ} {e f : ℂ × ℂ} {G : Finset (ℂ × ℂ)}

def positions (P : Finset ℂ) (i j : ℕ) (x : ℂ) := (place P i x + place P j x).toNat

theorem positions_lt (hp : Clean P) (i j : ℕ) (hx : x ∈ P) :
    positions P i j x < 2*P.card := by
  have := slot_range hp i hx
  have := slot_range hp j hx
  unfold positions
  omega

theorem gap {a b : ℕ} (hh : 0 < H) (he : a/H = b/H) : a < b+H := by
  have h := Nat.lt_mul_div_succ a hh
  rw [he,mul_add,mul_one] at h
  exact h.trans_le (Nat.add_le_add_right (Nat.mul_div_le b H) _)

theorem Pair.close (h : Pair P i j e) (g : Pair P i j f) (hp : Clean P)
    (hh : 0 < H) (he : positions P i j e.1 / H = positions P i j f.1 / H) :
    place P i e.1 < place P i f.1 + (H:ℤ) ∧
    place P j e.1 < place P j f.1 + (H:ℤ) := by
  have hl := gap hh he
  have hi := slot_range hp i h.left
  have hj := slot_range hp j h.left
  have hi' := slot_range hp i g.left
  have hj' := slot_range hp j g.left
  unfold positions at hl
  rcases le_total (place P i e.1) (place P i f.1) with hle|hle
  · have := h.left_order hp g hle
    omega
  have := g.left_order hp h hle
  omega

def key (P : Finset ℂ) (L H : ℕ) (e : ℂ × ℂ) :=
  let a := start P L e
  (tick P e.1 e.2,positions P a (a+L) e.1 / H)

structure Eligible (P : Finset ℂ) (L H k u : ℕ) (e : ℂ × ℂ) : Prop where
  pair : Pair P (start P L e) (start P L e+L) e
  far : Far P L H e
  fresh : e ∉ tagged P k u

theorem Eligible.mem (h : Eligible P L H k u e) (hp : Clean P) :
    key P L H e ∈ range (lines P).card ×ˢ range (2*P.card/H+1) := by
  have he := h.pair.edge (t:=tick P e.1 e.2) rfl
  refine mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩
  · rw [card_lines]
    exact he.bound.trans_le card_image_le
  exact Nat.lt_succ_of_le (Nat.div_le_div_right
    (positions_lt hp (start P L e) (start P L e+L) h.pair.left).le)

theorem Eligible.across (h : Eligible P L H k u e) (g : Eligible P L H k u f)
    (hp : Clean P) (hh : 0 < H) (he : key P L H e = key P L H f) :
    meeting P (start P L e) (start P L e+L) e.1 f.2 := by
  simp only [key,Prod.mk.injEq] at he
  have ht : start P L e = start P L f := by unfold start;rw [he.1]
  have hf := g.pair
  have hg := g.far
  have hm := he.2
  unfold Far at hg
  rw [← ht] at hf hg hm
  have h₁ := (h.pair.close hf hp hh hm).1
  have h₂ := (hf.close h.pair hp hh hm.symm).2
  exact (meets_iff hp h.pair.left g.pair.right (Nat.le_add_right ..)).mpr
    ⟨h₁.trans_le hg.1,by omega⟩

theorem sparse_fiber (hp : Clean P) (hb : LineBound P B) (hc : Scale B D u r s)
    (hh : 0 < H) (ht : ∀ e ∈ G, Eligible P (D*r) H (markWidth D) u e)
    {a : ℕ × ℕ} (he : ∀ e ∈ G, key P (D*r) H e = a) : G.card < 3*r := by
  by_contra! h
  let i := (a.1/(D*r))*(D*r)
  have h₁ (e) (he' : e ∈ G) : tick P e.1 e.2 = a.1 := congrArg Prod.fst (he _ he')
  have h₂ (e) (he' : e ∈ G) : start P (D*r) e = i := by rw [start,h₁ e he']
  have hg : Group P i (i+D*r) a.1 G := by
    refine ⟨?_,h₁,?_⟩
    · intro e he'
      rw [← h₂ _ he']
      exact (ht _ he').pair
    intro e he' f hf'
    rw [← h₂ _ he']
    exact (ht _ he').across (ht _ hf') hp hh ((he _ he').trans (he _ hf').symm)
  obtain ⟨e,he'⟩ := card_pos.mp (lt_of_lt_of_le (by have := hc.pos;omega) h)
  have h₃ := (hg.pairs _ he').cross.2
  rw [hg.time _ he'] at h₃
  obtain ⟨U,V,W,α,hs⟩ := hg.select hp h₃.1 h₃.2.le h
  obtain ⟨f,hf,hc'⟩ := hs.marked hp hb hc
  exact (ht _ hf).fresh hc'

end Directions.BandGap.Lift.SpanCount
