module

public import Addenda.Results.PeakSelect

/-!
# The selected vertices and the exceptional points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Peak

open Third LinearBound Trim Duo Radius Conductor Chord

variable {h k n m a i j : ℕ} {x y z p q d : ℂ} {A B T U V S P Q : Finset ℂ}

def ringSet (U : Finset ℂ) (z : ℂ) := insert 1 (insert (conj z) (insert (z^2) U))

def poles (z : ℂ) (k : ℕ) := insert (1+z) ((Icc 2 k).image (Nat.cast : ℕ → ℂ))

def shape (U : Finset ℂ) (z : ℂ) (k : ℕ) := ringSet U z ∪ poles z k

def rear (P : Finset ℂ) (z : ℂ) := negs (insert 0 (P.erase (conj z)))

theorem ring_mem : x ∈ ringSet U z ↔ x = 1 ∨ x = conj z ∨ x = z^2 ∨ x ∈ U := by
  simp only [ringSet,mem_insert]

theorem pole_mem : p ∈ poles z k ↔ p = 1+z ∨ ∃ i : ℕ, 2 ≤ i ∧ i ≤ k ∧ p = i := by
  simp only [poles,mem_insert,mem_image,mem_Icc]
  grind

theorem rear_mem : x ∈ rear P z ↔ -x = 0 ∨ (-x ≠ conj z ∧ -x ∈ P) := by
  rw [rear,mem_negs,mem_insert,mem_erase]

theorem Pick.ring_sub (a : Pick U z h k) : ringSet U z ⊆ roots h :=
  insert_subset ((mem_roots a.pos).mpr (one_pow _))
    (insert_subset a.back (insert_subset a.rot a.sub))

theorem Pick.circle_clear (a : Pick U z h k)
    (hx : x ∈ (ringSet U z).erase 1) (hk : 2 ≤ k) : free x := by
  obtain ⟨hn,hx⟩ := mem_erase.mp hx
  rcases (ring_mem.mp hx).resolve_left hn with rfl|rfl|hx
  · exact a.free_back
  · exact a.free_sq
  exact a.clear _ hx hk

theorem Pick.ring_card (a : Pick U z h k) : (ringSet U z).card = U.card+3 := by
  have hr : z^2 ∉ U := fun e => a.fresh _ e a.rotated
  have hne : conj z ≠ z^2 := by
    intro e
    have hf := unit_conj a.unit
    rw [e,←pow_succ'] at hf
    exact a.long.ne (show 0 < 3 by decide) (by decide) hf
  have hb : conj z ∉ insert (z^2) U := fun e =>
    (mem_insert.mp e).elim hne (fun h => a.fresh _ h a.axis)
  have ht : (1:ℂ) ∉ insert (conj z) (insert (z^2) U) := by
    intro he
    simp only [mem_insert] at he
    rcases he with he|he|he
    · exact a.free_back (by rw [←he,one_pow])
    · exact a.free_sq (by rw [←he,one_pow])
    exact a.drop he
  rw [ringSet,card_insert_of_notMem ht,card_insert_of_notMem hb,card_insert_of_notMem hr]

theorem Base.nonint (b : Base z h) (i : ℕ) : 1+z ≠ (i:ℂ) := by
  intro he
  have ht := congrArg (conj) he
  rw [map_add,map_one,map_natCast,←he] at ht
  exact b.complex (add_left_cancel ht)

theorem Base.pole_card (b : Base z h) (hk : 1 ≤ k) : (poles z k).card = k := by
  have he : 1+z ∉ (Icc 2 k).image (Nat.cast : ℕ → ℂ) := by
    intro hx
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    exact b.nonint i hi.symm
  rw [poles,card_insert_of_notMem he,card_image_of_injective _ Nat.cast_injective,Nat.card_Icc]
  omega

theorem Base.pole_off (b : Base z h) (hp : p ∈ poles z k) : ‖p‖ ≠ 1 := by
  rcases pole_mem.mp hp with rfl|⟨i,hi,_,rfl⟩
  · exact b.long.out b.unit
  rw [norm_natCast]
  exact_mod_cast (show i ≠ 1 by omega)

theorem Base.pole_pos (b : Base z h) (hp : p ∈ poles z k) : 0 < p.re := by
  rcases pole_mem.mp hp with rfl|⟨i,hi,_,rfl⟩
  · have he := Duo.unit_pair b.unit (show ‖(-1:ℂ)‖ = 1 by simp)
      (fun e => b.plus (by rw [e,add_neg_cancel]))
    have ha := normSq_eq_norm_sq (z + -1)
    have hb := normSq_eq_norm_sq z
    simp only [normSq_apply,add_re,neg_re,one_re,add_im,neg_im,one_im,neg_zero,add_zero,b.unit] at ha hb
    rw [add_re,one_re]
    nlinarith [norm_nonneg (z + -1)]
  rw [natCast_re]
  positivity

theorem Pick.point (a : Pick U z h k) (hx : x ∈ shape U z k) :
    x ≠ 0 ∧ -x ∉ shape U z k := by
  constructor
  · rcases mem_union.mp hx with hx|hx
    · exact unit_ne (roots_unit a.pos (a.ring_sub hx))
    intro he
    have ht := a.pole_pos hx
    simp [he] at ht
  intro hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact not_neg a.pos a.odd (a.ring_sub hy) (a.ring_sub hx) rfl
  · exact a.pole_off hy (by rw [norm_neg,roots_unit a.pos (a.ring_sub hx)])
  · exact a.pole_off hx (by simpa using roots_unit a.pos (a.ring_sub hy))
  have ht := a.pole_pos hx
  have hu := a.pole_pos hy
  rw [neg_re] at hu
  linarith

theorem Pick.contains (_a : Pick U z h k) : conj z ∈ shape U z k :=
  mem_union_left _ (ring_mem.mpr (.inr (.inl rfl)))

theorem Pick.head (a : Pick U z h k) : shape U z k ∩ negs (rear (shape U z k) z) =
    (shape U z k).erase (conj z) := by
  ext x
  rw [mem_inter,mem_negs,rear_mem,neg_neg,mem_erase]
  constructor
  · rintro ⟨hx,he|he⟩
    · exact ((a.point hx).1 he).elim
    exact he
  exact fun h => ⟨h.2,.inr h⟩

theorem Pick.sizes (a : Pick U z h k) (hk : 1 ≤ k) :
    let P := shape U z k
    let Q := rear P z
    P.card = (ringSet U z).card+k ∧ Q.card = P.card ∧ Disjoint P Q ∧
    (P ∩ negs Q).card+1 = P.card := by
  have hd : Disjoint (ringSet U z) (poles z k) := disjoint_left.mpr
    (fun x hx hy => a.pole_off hy (roots_unit a.pos (a.ring_sub hx)))
  have hz : 0 ∉ (shape U z k).erase (conj z) := fun h => (a.point (mem_erase.mp h).2).1 rfl
  refine ⟨by rw [shape,card_union_of_disjoint hd,a.pole_card hk],?_,disjoint_left.mpr ?_,?_⟩
  · rw [rear,negs_size,card_insert_of_notMem hz,card_erase_add_one a.contains]
  · intro x hx hy
    rcases rear_mem.mp hy with he|he
    · exact (a.point hx).1 (neg_eq_zero.mp he)
    exact (a.point hx).2 he.2
  rw [a.head,card_erase_add_one a.contains]

theorem Pick.unit_iff (a : Pick U z h k) :
    x ∈ ringSet U z ↔ x ∈ shape U z k ∧ ‖x‖ = 1 := by
  refine ⟨fun h => ⟨mem_union_left _ h,roots_unit a.pos (a.ring_sub h)⟩,fun ⟨hx,he⟩ =>
    (mem_union.mp hx).resolve_right (fun h => a.pole_off h he)⟩

theorem Pick.rim (a : Pick U z h k) (x : ℂ) :
    x ∈ Duo.rim (ringSet U z) ((ringSet U z).erase (conj z)) ↔
      x ∈ shape U z k ∪ rear (shape U z k) z ∧ ‖x‖ = 1 := by
  change x ∈ ringSet U z ∪ negs ((ringSet U z).erase (conj z)) ↔ _
  rw [mem_union,mem_negs,mem_erase,mem_union,rear_mem,
    a.unit_iff (x := x),a.unit_iff (x := -x),norm_neg]
  have ha : -x = 0 → ‖x‖ ≠ 1 := by
    intro e
    simp [neg_eq_zero.mp e]
  tauto

end Peak

end Directions
