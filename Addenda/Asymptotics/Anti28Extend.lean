module

public import Addenda.Asymptotics.Anti28Template

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


namespace Param

variable {S B : Finset ℝ} {r : ℕ} {T : ℝ → V → ℝ} {L : ↥B → ℝ → ℝ}

/-- Complete the missing diagonal by interpolating first on a set of r+1
parameters, and then on the complementary set. -/
theorem Template.recover (h : Template S r T) (hB : B ⊆ S)
    (hd : r+1 < (S \ B).card)
    (hi : ∀ f, Poly r f → ∀ x, ∑ i : ↥B, f i * L i x = f x)
    (s : ℝ) (hs : s ∈ S) (t : ℝ) :
    ∑ i : ↥B, T i (dir i t) * L i s = T s (dir s t) := by
  have aux (x : ℝ) (hx : x∈S \ B) :
      ∑ i : ↥B, T i (dir i x) * L i s = -T x (dir x s) := by
    rw [← hi _ (dir_poly (h.row x (mem_sdiff.mp hx).1).form x) s,
      ← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    have he : i.val≠x := by
      intro hix
      exact (mem_sdiff.mp hx).2 (hix ▸ i.property)
    rw [h.skew (hB i.property) (mem_sdiff.mp hx).1 he,neg_mul]
  have hf : Poly r (fun x => ∑ i : ↥B, T i (dir i x) * L i s) :=
    Poly.sum (f:=fun i : ↥B => fun x => T i (dir i x) * L i s)
      fun i _ => (dir_poly (h.row i (hB i.property)).form i).mul_const _
  have hN : r < ((S \ B).erase s).card := by
    by_cases hmem : s∈S \ B
    · rw [card_erase_of_mem hmem]
      omega
    rw [erase_eq_of_notMem hmem]
    omega
  refine hf.ext (dir_poly (h.row s hs).form s) hN ?_ t
  intro x hx
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  exact (aux x hx).trans (h.skew hs (mem_sdiff.mp hx).1 hne.symm).symm

/-- Carry the pencil at s to the pencil at b, preserving the parameter
of the other intersection with the reference conic. -/
def transfer (s b : ℝ) (Y : V) : V :=
  ![0,Y 1-s*Y 0,Y 2-s*Y 1+b*(Y 1-s*Y 0)]

theorem transfer_shift (s b : ℝ) (Y : V) (a : ℝ) :
    transfer s b (Y+a • point s) = transfer s b Y := by
  funext i
  fin_cases i <;> simp [transfer,point] <;> ring

theorem transfer_dir (s b t : ℝ) : transfer s b (dir s t) = dir b t := by
  funext i
  fin_cases i <;> simp [transfer,dir,add_comm]

theorem transfer_form (s b : ℝ) : ∀ i, Form 1 (fun Y => transfer s b Y i) := by
  intro i
  have hx := (Form.coord 1).sub ((Form.coord 0).smul s)
  fin_cases i
  · exact Form.zero 1
  · exact hx
  · exact ((Form.coord 2).sub ((Form.coord 1).smul s)).add (hx.smul b)

theorem transfer_poly (b : ℝ) (Y : V) : ∀ i, Poly 1 (fun s => transfer s b Y i) := by
  intro i
  have hx := (Poly.const 1 (Y 1)).sub (Poly.id.mul_const (Y 0))
  fin_cases i
  · exact Poly.const 1 0
  · exact hx
  · exact ((Poly.const 1 (Y 2)).sub (Poly.id.mul_const (Y 1))).add (hx.scale b)

/-- Polynomial extension to all points of a parametrized conic. -/
structure Extension (S : Finset ℝ) (r : ℕ) (T U : ℝ → V → ℝ) : Prop where
  row : ∀ s, Pencil (point s) r (U s)
  poly : ∀ Y, Poly (r+r) (fun s => U s Y)
  agree : ∀ s ∈ S, ∀ Y, U s Y = T s Y

theorem Template.extend (h : Template S r T) (hS : 2*r+2 < S.card) :
    ∃ U, Extension S r T U := by
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq (s:=S) (n:=r+1) (by omega)
  obtain ⟨L,hL,hi⟩ := Poly.formula (S:=B) (r:=r) (by omega)
  let U := fun s (Y : V) => ∑ i : ↥B, T i (transfer s i Y) * L i s
  have hrow (s : ℝ) : Pencil (point s) r (U s) := by
    constructor
    · refine Form.sum (f:=fun i : ↥B => fun Y => T i (transfer s i Y) * L i s) ?_
      intro i _
      have ht := (h.row i (hB i.property)).form.comp (y:=transfer s i) (transfer_form s i)
      simpa only [mul_comm] using ht.smul (L i s)
    intro Y a
    simp only [U,transfer_shift]
  refine ⟨U,hrow,?_,?_⟩
  · intro Y
    refine Poly.sum (f:=fun i : ↥B => fun s => T i (transfer s i Y) * L i s) ?_
    intro i _
    have ht := (h.row i (hB i.property)).form.poly
      (y:=fun s => transfer s i Y) (transfer_poly i Y)
    rw [Nat.mul_one] at ht
    exact ht.mul (hL i)
  intro s hs
  apply pencil_ext (hrow s) (h.row s hs)
  intro t
  have hd : r+1 < (S \ B).card := by
    rw [card_sdiff_of_subset hB,hc]
    omega
  simpa only [U,transfer_dir] using h.recover hB hd hi s hs t

variable {U : ℝ → V → ℝ}

theorem Extension.reciprocal (h : Extension S r T U) (hS : r+r < S.card)
    {q : V} {f : V → ℝ} (hf : Form r f)
    (he : ∀ s ∈ S, T s q = -(-1:ℝ)^r * f (point s)) (s : ℝ) :
    U s q = -(-1:ℝ)^r * f (point s) := by
  refine (h.poly q).ext ((point_poly hf).scale _) hS ?_ s
  exact fun t ht => (h.agree t ht q).trans (he t ht)

theorem Extension.swap (h : Extension S r T U) (hS : r+r < S.card)
    (ht : Template S r T) (s t : ℝ) :
    U s (point t) = -(-1:ℝ)^r * U t (point s) := by
  refine h.reciprocal hS (h.row t).form ?_ s
  intro x hx
  rw [h.reciprocal hS (ht.row x hx).form (fun y hy => ht.swap y hy x hx) t,
    ← mul_assoc,sign_sq,one_mul]

end Param
end Directions.Anti

