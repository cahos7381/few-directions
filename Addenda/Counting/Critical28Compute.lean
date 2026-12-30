module

public import Addenda.Counting.Critical28RunBuild

/-!
# Finite evaluation of all counts and reflection types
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

/-- A row is a set of pairs (positive multiplicity, reflection bit).
The finite recursion visits orders below the initial rank. -/
abbrev Row := Finset (ℕ × Bool)

def leaves (n : ℕ) (o : Bool) (k : ℕ) : Row :=
  (if k=1 ∧ (o=true → 2<n) then {(2,true)} else ∅) ∪
  (if 2≤k ∧ 2*k∣n ∧ (o=true → 2*k<n) then {(primitiveCount k,true)} else ∅) ∪
  (if 2≤k ∧ (n=0 ∨ 2*k<n) then {(2,true)} else ∅)

def branches (n : ℕ) (o : Bool) (h r e : ℕ) (inside : Bool → Row) : Row :=
  (if 0<r ∧ 2*e≤h ∧ h∣n ∧ (n=0 ∨ (2*r+1)*h<n) then
    (inside false).image (fun u => (u.1,false)) else ∅) ∪
  (if 0<r ∧ 2*e<h ∧ (2*r+1)*h∣n ∧ (o=true → (2*r+1)*h<n) then
    (inside true).image (fun u => (u.1*2^r,u.2)) else ∅)

def rows : ℕ → ℕ → Bool → ℕ → Row
  | 0, _, _, _ => ∅
  | q+1, n, o, k =>
    leaves n o k ∪ (range k).biUnion (fun h =>
      branches n o h (k/h) (k%h) (fun b => rows q h b (k%h)))

theorem if_row {a : ℕ × Bool} {P : Prop} [Decidable P] {S : Row} :
    a∈(if P then S else ∅) ↔ P ∧ a∈S := by split <;> simp_all

theorem terminal {w : ℕ × Bool} (hm : w∈leaves n o k) : Table n o k w.1 w.2 := by
  simp only [leaves,mem_union,if_row,mem_singleton] at hm
  rcases hm with (⟨⟨rfl,hc⟩,rfl⟩|⟨⟨hk,hd,hc⟩,rfl⟩)|⟨⟨hk,hc⟩,rfl⟩
  · exact Table.single hc
  · exact Table.puncture hk hd hc
  · exact Table.long hk hc

theorem rows_sound {w : ℕ × Bool} (hm : w∈rows q n o k) : Table n o k w.1 w.2 := by
  induction q generalizing w n o k with
  | zero => simp [rows] at hm
  | succ q ih =>
    rw [rows,mem_union] at hm
    rcases hm with h|h
    · exact terminal h
    obtain ⟨h,_,hx⟩ := mem_biUnion.mp h
    have he : k=k/h*h+k%h := by rw [mul_comm,Nat.div_add_mod]
    simp only [branches,mem_union,if_row,mem_image] at hx
    rcases hx with ⟨⟨hr,hs,hd,hf⟩,⟨p,f⟩,hi,rfl⟩|⟨⟨hr,hs,hd,hc⟩,⟨p,f⟩,hi,rfl⟩
    · nth_rw 1 [he]
      exact Table.run (f:=f) hr hs hd hf (ih (w:=(p,f)) hi)
    nth_rw 1 [he]
    exact Table.whole hr hs hd hc (ih (w:=(p,f)) hi)

theorem row_indices (hr : 0<r) (hp : 0<e) (hs : 2*e≤h) :
    h<r*h+e ∧ (r*h+e)/h=r ∧ (r*h+e)%h=e ∧ e<r*h+e := by
  have hh : e<h := by omega
  have hl := Nat.le_mul_of_pos_left h hr
  rw [mul_comm r h,Nat.mul_add_div (by omega : 0<h),Nat.div_eq_of_lt hh,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hh,mul_comm h r]
  omega

theorem Table.appears (s : Table n o k p f) (hq : k≤q) : (p,f)∈rows q n o k := by
  induction s generalizing q with
  | single hc =>
    cases q with
    | zero => omega
    | succ q =>
      rw [rows,mem_union]
      exact Or.inl (mem_union_left _ (mem_union_left _ (if_row.mpr ⟨⟨rfl,hc⟩,mem_singleton_self _⟩)))
  | puncture hk hd hc =>
    cases q with
    | zero => omega
    | succ q =>
      rw [rows,mem_union]
      exact Or.inl (mem_union_left _ (mem_union_right _
        (if_row.mpr ⟨⟨hk,hd,hc⟩,mem_singleton_self _⟩)))
  | long hk hc =>
    cases q with
    | zero => omega
    | succ q =>
      rw [rows,mem_union]
      exact Or.inl (mem_union_right _ (if_row.mpr ⟨⟨hk,hc⟩,mem_singleton_self _⟩))
  | run steps side group fit inner ih =>
    obtain ⟨hh,hr,he,hv⟩ := row_indices steps inner.rank side
    cases q with
    | zero => omega
    | succ q =>
      rw [rows,mem_union]
      refine Or.inr (mem_biUnion.mpr ⟨_,mem_range.mpr hh,?_⟩)
      rw [hr,he,branches,mem_union,if_row]
      exact Or.inl ⟨⟨steps,side,group,fit⟩,mem_image.mpr ⟨_,ih (by omega),rfl⟩⟩
  | whole steps side group clear inner ih =>
    obtain ⟨hh,hr,he,hv⟩ := row_indices steps inner.rank side.le
    cases q with
    | zero => omega
    | succ q =>
      rw [rows,mem_union]
      refine Or.inr (mem_biUnion.mpr ⟨_,mem_range.mpr hh,?_⟩)
      rw [hr,he,branches,mem_union]
      exact Or.inr (if_row.mpr ⟨⟨steps,side,group,clear⟩,mem_image.mpr ⟨_,ih (by omega),rfl⟩⟩)

theorem rows_exact (hn : n≠1) (hc : o=true → 0<n) :
    (p,f)∈rows k n o k ↔ ∃ T, Entry T n o k p ∧ mirror T=f :=
  (show (p,f)∈rows k n o k ↔ Table n o k p f from
    ⟨fun h => rows_sound h,fun h => h.appears le_rfl⟩).trans (attainable hn hc)


end Critical

end Bands
end Directions
