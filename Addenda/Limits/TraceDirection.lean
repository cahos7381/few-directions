module

public import Addenda.Limits.TraceDiameters

/-!
# A single exceptional direction for each nonsymmetric four-set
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

open LinearBound

def vector (a b c d : ℂ) :=
  det a b • (d-c) + det c d • (b-a)

theorem difference (a b c d u : ℂ) :
    turn a b u*turn c d u - turn a b (-u)*turn c d (-u) =
      2*det (vector a b c d) u := by
  simp only [turn,vector,det,smul_re,smul_im,smul_eq_mul,add_re,add_im,neg_re,neg_im,
    sub_re,sub_im]
  ring

theorem endpoints (hu : Phase.UnitSet X) (hX : X = {s.1,s.2,t.1,t.2})
    (hs : s ∈ X.offDiag) (ht : t ∈ X.offDiag) (hz : ‖z‖ = 1) :
    turn s.1 s.2 z * turn t.1 t.2 z = 0 ↔ z ∈ X := by
  constructor
  · intro hh
    by_contra hn
    have hg : General (insert z X) :=
      Phase.UnitSet.general (fun x hx => (mem_insert.mp hx).elim
        (fun h => h.symm ▸ hz) (hu x))
    have h (r) (hr : r ∈ X.offDiag) : turn r.1 r.2 z ≠ 0 := by
      obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hr
      exact hg.turn_ne (mem_insert_of_mem ha) (mem_insert_of_mem hb) (mem_insert_self ..)
        hne (fun e => hn (e ▸ ha)) (fun e => hn (e ▸ hb))
    exact mul_ne_zero (h s hs) (h t ht) hh
  intro hh
  rw [hX] at hh
  simp only [mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl <;> simp [turn,det,mul_comm]

theorem vector_zero (hu : Phase.UnitSet X) (hx : X.card = 4) {r : Packed} (hr : r ∈ orders X) :
    vector r.1.1 r.1.2 r.2.1 r.2.2 = 0 ↔ SymmetricAtZero X := by
  obtain ⟨hs,ht,hX⟩ := parts hx hr
  let V := vector r.1.1 r.1.2 r.2.1 r.2.2
  have hv (x) (hm : x ∈ X) : det V x = 0 ↔ -x ∈ X := by
    have h := difference r.1.1 r.1.2 r.2.1 r.2.2 x
    rw [(endpoints hu hX hs ht (hu _ hm)).mpr hm] at h
    rw [←endpoints hu hX hs ht (show ‖-x‖ = 1 by rw [norm_neg,hu _ hm])]
    unfold V
    constructor <;> intro h' <;> linarith only [h,h']
  constructor
  · intro h x hm
    exact (hv x hm).mp (by simp [V,h,det])
  intro h
  change V = 0
  by_contra hn
  have hne : -V.im ≠ 0 ∨ V.re ≠ 0 := by
    by_contra! h
    exact hn (Complex.ext h.2 (neg_eq_zero.mp h.1))
  have h₂ := hu.general.line_card (c := 0) hne (fun x hm => by
    have he := (hv x hm).mpr (h x hm)
    unfold det at he
    linarith only [he])
  omega

def axis (X : Finset ℂ) : ℂ :=
  if hx : X.card = 4 then
    let r := (card_pos.mp (show 0 < (orders X).card by rw [orders_card hx];decide)).choose
    vector r.1.1 r.1.2 r.2.1 r.2.2
  else 0

theorem order_axis (hx : X.card = 4) :
    ∃ r ∈ orders X, axis X = vector r.1.1 r.1.2 r.2.1 r.2.2 := by
  have h : (orders X).Nonempty :=
    card_pos.mp (show 0 < (orders X).card by rw [orders_card hx];decide)
  exact ⟨h.choose,h.choose_spec,by rw [axis,dite_eq_left hx]⟩

theorem axis_zero (hu : Phase.UnitSet X) (hx : X.card = 4) :
    axis X = 0 ↔ SymmetricAtZero X := by
  obtain ⟨r,hr,he⟩ := order_axis hx
  rw [he]
  exact vector_zero hu hx hr

theorem Pair.direction (p : Pair O A u (-u)) (ha : 5 ≤ A.card)
    (hs : X ⊆ A) (hx : X.card = 4) :
    OnConic (insert (-u) (insert u X)) ↔ det (axis X) u = 0 := by
  obtain ⟨r,hr,he⟩ := order_axis hx
  obtain ⟨hs',ht',hX⟩ := parts hx hr
  have hm : X.offDiag ⊆ A.offDiag := by
    intro s h
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h
    exact mem_offDiag.mpr ⟨hs hx,hs hy,hxy⟩
  have h := difference r.1.1 r.1.2 r.2.1 r.2.2 u
  rw [he,show OnConic (insert (-u) (insert u X)) ↔
    ratio u (-u) r.1 * ratio u (-u) r.2 = power u / power (-u) from
      ⟨p.condition (hm hs') (hm ht') hX hx,p.sufficient ha (hm hs') (hm ht') hX hx⟩]
  rw [show power (-u) = power u by rw [power,power,norm_neg],div_self (power_ne p.first),
    ratio,ratio,div_mul_div_comm,div_eq_iff (mul_ne_zero (p.good (hm hs')).2 (p.good (hm ht')).2),
    one_mul]
  constructor <;> intro h' <;> linarith only [h,h']

end Trace

end Directions
