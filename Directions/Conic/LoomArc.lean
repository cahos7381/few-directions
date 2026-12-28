module

public import Directions.Conic.LoomBends

/-!
A conic portion and a set of external observers cannot form a
large complete rectangle inside a short block of directions.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Views.Spread Observers Sweep Sweep.Equation
variable {P A B X U : Finset ℂ} {i j r D k t a b u : ℕ} {x y z v : ℂ}
    {F : Branch} {f : ℕ → ℂ} {G : Finset ℝ} {d : Bool}

theorem faced_ray (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hv : v ∈ P)
    (hxy : faced P i j d x y) (hzv : faced P i j d z v) (he : tick P x y = tick P z v) :
    ray (y-x) = ray (v-z) := by
  cases d
  · exact Reverse.reverse_ray hx hy hz hv (show meeting P i j y x from hxy).1
      (show meeting P i j v z from hzv).1 he
  exact ray_tick hx hy hz hv (show meeting P i j x y from hxy).1
    (show meeting P i j z v from hzv).1 he

def watching (P A : Finset ℂ) (i D : ℕ) (f : ℕ → ℂ) (a : ℕ) : Finset ℂ :=
  A.filter fun x => stableBand P i D x f a

theorem watching_density (hp : Regular P) (ha : A ⊆ P)
    (hf : Arc P F f r) (hr : 512 ≤ r)
    (hc : ∀ x ∈ A, ∀ k < 3*r, faced P i (i+D*r) d x (f k)) :
    r*A.card ≤ 2*mass (range r) (watching P A i D f) := by
  let R (a : ℕ) (x : ℂ) := stableBand P i D x f a
  have h (x : ℂ) (hx : x ∈ A) : r ≤ 2*((range r).filter (fun a => R a x)).card :=
    many_stable hp (ha hx) hf hr (hc x hx)
  have hs := sum_le_sum h
  rw [sum_const_nat (m := r) (fun _ _ => rfl),← mul_sum,Nat.mul_comm A.card] at hs
  apply hs.trans
  apply Nat.mul_le_mul_left
  exact le_of_eq (by
    calc
      _ = ∑ x ∈ A, ∑ a ∈ range r, if R a x then 1 else (0 : ℕ) := by simp
      _ = ∑ a ∈ range r, ∑ x ∈ A, if R a x then 1 else (0 : ℕ) := sum_comm
      _ = _ := by simp [R,watching,mass])

theorem read_time (h₁ : i ≤ a) (h₂ : i ≤ b)
    (h : (a-i)/(256*D)=(b-i)/(256*D)) (hm : (a-i)%(256*D)=(b-i)%(256*D)) :
    a=b := by
  have hv := Nat.mod_add_div (a-i) (256*D)
  rw [hm,h,Nat.mod_add_div] at hv
  omega

theorem watching_records (ha : A ⊆ P) (hd : 0 < D)
    (hf : Arc P F f r) (hc : ∀ x ∈ A, ∀ k < 3*r, faced P i (i+D*r) d x (f k)) :
    (observations (range r) (triples f) (watching P A i D f)).card ≤
      D*r*((256*D)*(256*D)) := by
  let S := entries (range r) (watching P A i D f)
  let t (e : ℕ × ℂ) (k : ℕ) := tick P e.2 (f (3*e.1+k))
  let code (e : ℕ × ℂ) := (t e 0,(t e 1-i)%(256*D),(t e 2-i)%(256*D))
  let W := Ico i (i+D*r) ×ˢ (range (256*D) ×ˢ range (256*D))
  have mem (e : ℕ × ℂ) (he : e ∈ S) :
      e.1 < r ∧ e.2 ∈ A ∧ stableBand P i D e.2 f e.1 := by
    obtain ⟨h₀,h₁⟩ := entry.mp he
    exact ⟨mem_range.mp h₀,(mem_filter.mp h₁).1,(mem_filter.mp h₁).2⟩
  have hW : S.image code ⊆ W := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨h₀,h₁,_⟩ := mem e he
    exact mem_product.mpr ⟨mem_Ico.mpr (faced_tick (hc e.2 h₁ (3*e.1+0) (by omega))),
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
        mem_range.mpr (Nat.mod_lt _ (by positivity))⟩⟩
  have hsame : ∀ e ∈ S, ∀ v ∈ S, code e = code v →
      record (triples f) e = record (triples f) v := by
    intro e he v hv hcd
    obtain ⟨h₀,h₁,he₁,he₂⟩ := mem e he
    obtain ⟨h₂,h₃,hv₁,hv₂⟩ := mem v hv
    have heq (k : ℕ) (hk : k < 3) (ht : t e k = t v k) :
        ray (f (3*e.1+k)-e.2) = ray (f (3*v.1+k)-v.2) :=
      faced_ray (ha h₁) (hf.mem (3*e.1+k) (by omega))
        (ha h₃) (hf.mem (3*v.1+k) (by omega))
        (hc _ h₁ (3*e.1+k) (by omega)) (hc _ h₃ (3*v.1+k) (by omega)) ht
    obtain ⟨h₄,h₅⟩ := Prod.mk.inj hcd
    obtain ⟨h₅,h₆⟩ := Prod.mk.inj h₅
    have hb : band P i D e.2 (f (3*e.1)) = band P i D v.2 (f (3*v.1)) :=
      congrArg (fun k => (k-i)/(256*D)) h₄
    exact Prod.ext (heq 0 (by decide) h₄)
      (Prod.ext (heq 1 (by decide) (read_time
        (faced_tick (hc _ h₁ _ (by omega))).1 (faced_tick (hc _ h₃ _ (by omega))).1
        (he₁.symm.trans (hb.trans hv₁)) h₅)) (heq 2 (by decide) (read_time
        (faced_tick (hc _ h₁ _ (by omega))).1 (faced_tick (hc _ h₃ _ (by omega))).1
        (he₂.symm.trans (hb.trans hv₂)) h₆)))
  have hcard : (S.image (record (triples f))).card ≤ (S.image code).card := by
    have hpre : ∀ z ∈ S.image code, ∃ e ∈ S, code e = z := fun _ hz => mem_image.mp hz
    choose! g hg he using hpre
    apply card_le_card_of_surjOn (fun z => record (triples f) (g z))
    intro z hz
    obtain ⟨e,he',rfl⟩ := mem_image.mp hz
    have hz' := mem_image_of_mem code he'
    exact ⟨code e,hz',hsame _ (hg _ hz') _ he' (he _ hz')⟩
  rw [← entries_image]
  exact hcard.trans ((card_le_card hW).trans_eq (by simp [W]))

theorem arc_gain (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P)
    (hs : ∀ y ∈ B, IsHit F y) (hna : A.card = 3*r) (hnb : B.card = 3*r)
    (hc : ∀ x ∈ A, ∀ y ∈ B, faced P i (i+D*r) d x y)
    (hn₀ : 512 ≤ r) (hD : 0 < D) (hn : linearLimit 6 4 (budget (256*D)) < 6*r) :
    ∃ X ⊆ A ∪ B, OnConic X ∧ 6*r ≤ factor (256*D) * X.card ∧
      (A ∩ X).Nonempty ∧ 2*r ≤ factor (256*D) * (B ∩ X).card := by
  have hr : 0 < r := by omega
  have hab : Disjoint A B := disjoint_left.mpr (fun x hx hy => faced_ne (hc x hx x hy) rfl)
  have hn' : (A ∪ B).card = 6*r := by
    rw [card_union_of_disjoint hab,hna,hnb]
    omega
  let Y := B.image Complex.re
  have hY : Y.card = 3*r :=
    (card_image_of_injOn (hp.sep.mono (coe_subset.mpr hb))).trans hnb
  have h : ∀ k, ∀ hk : k < 3*r, ∃ y ∈ B, y.re = Y.orderEmbOfFin hY ⟨k,hk⟩ :=
    fun k hk => mem_image.mp (Y.orderEmbOfFin_mem hY ⟨k,hk⟩)
  choose! f hf he using h
  have ho (k l) (hkl : k < l) (hl : l < 3*r) : (f k).re < (f l).re := by
    rw [he _ (hkl.trans hl),he _ hl]
    exact (Y.orderEmbOfFin hY).strictMono hkl
  have hne (k l : ℕ) (hk : k < l) (hl : l < 3*r) : f k ≠ f l :=
    ne_of_apply_ne _ (ho k l hk hl).ne
  have hw : Arc P F f r := ⟨fun k hk => hb (hf _ hk),fun k hk => hs _ (hf _ hk),ho⟩
  have hc' (x) (hx : x ∈ A) (k) (hk : k < 3*r) := hc x hx _ (hf k hk)
  have cfg : Observers.Sample (A ∪ B) (range r) (triples f) (watching P A i D f) := by
    refine ⟨hp.gen.mono (union_subset ha hb),?_,?_,?_,?_⟩
    · intro a ha'
      have hlt := mem_range.mp ha'
      exact ⟨mem_union_right _ (hf _ (by omega)),mem_union_right _ (hf _ (by omega)),
        mem_union_right _ (hf _ (by omega)),hne _ _ (by omega) (by omega),
        hne _ _ (by omega) (by omega),hne _ _ (by omega) (by omega)⟩
    · intro a ha' b hb' he
      have ha₀ := mem_range.mp ha'
      have hb₀ := mem_range.mp hb'
      have he' : f (3*a) = f (3*b) := congrArg Tri.a he
      rcases lt_trichotomy a b with h|h|h
      · exact False.elim (hne _ _ (by omega) (by omega) he')
      · exact h
      exact False.elim (hne _ _ (by omega) (by omega) he'.symm)
    · intro a _ x hx
      exact mem_union_left _ (mem_filter.mp hx).1
    intro a ha' x hx
    have hlt := mem_range.mp ha'
    have h₀ (k : ℕ) (hk : k < 3*r) : x ≠ f k :=
      fun e => disjoint_left.mp hab (mem_filter.mp hx).1 (e ▸ hf _ hk)
    simpa only [Tri.pts,triples,mem_insert,mem_singleton,not_or] using
      (show x ≠ f (3*a) ∧ x ≠ f (3*a+1) ∧ x ≠ f (3*a+2) from
        ⟨h₀ _ (by omega),h₀ _ (by omega),h₀ _ (by omega)⟩)
  have hd : (range r).card * (A ∪ B).card ≤ 4 * mass (range r) (watching P A i D f) := by
    have H := watching_density hp ha hw hn₀ hc'
    rw [hna] at H
    rw [hn',card_range]
    linarith only [H]
  have hb₀ : (A ∪ B).card ≤ 6 * (range r).card := by rw [hn',card_range]
  have hk : (observations (range r) (triples f) (watching P A i D f)).card ≤
      budget (256*D) * (A ∪ B).card := by
    apply (watching_records ha hD hw hc').trans
    rw [hn']
    unfold budget
    rw [mul_right_comm (256*D)]
    apply Nat.mul_le_mul
    · linarith only [Nat.zero_le (D*r)]
    apply Nat.mul_le_mul <;> omega
  obtain ⟨X,hX,hQ,hq⟩ := direction_joint_observations cfg hd hb₀ hk (hn'.symm ▸ hn)
  refine ⟨X,hX,hQ,?_,?_,?_⟩
  · have hq' := hq.trans (Nat.mul_le_mul_left _ (onTrace_bound ..))
    rw [card_range,hn'] at hq'
    apply Nat.le_of_mul_le_mul_left _ hr
    exact hq'.trans_eq (by unfold factor;ring)
  · by_contra hem
    have hz (a : ℕ) : (watching P A i D f a ∩ X).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hy,hx'⟩ := mem_inter.mp hx
      exact hem ⟨x,mem_inter.mpr ⟨(mem_filter.mp hy).1,hx'⟩⟩
    simp only [onTrace,hz,sum_const_zero,mul_zero,card_range,hn'] at hq
    exact (Nat.mul_pos hr (show 0 < 6*r by omega)).not_ge hq
  let S := contained (range r) (triples f) X
  have hS : S.card ≤ (B ∩ X).card := by
    apply card_le_card_of_injOn (fun a => f (3*a))
    · intro a ha'
      obtain ⟨h,h'⟩ := mem_filter.mp ha'
      have hu := mem_range.mp h
      exact mem_inter.mpr ⟨hf _ (by omega),h' (by simp [triples,Tri.pts])⟩
    intro a ha' b hb' h
    have hu := mem_range.mp (mem_filter.mp ha').1
    have hv := mem_range.mp (mem_filter.mp hb').1
    rcases lt_trichotomy a b with hh|hh|hh
    · exact False.elim (hne _ _ (by omega) (by omega) h)
    · exact hh
    exact False.elim (hne _ _ (by omega) (by omega) h.symm)
  have hcount : onTrace (range r) (triples f) (watching P A i D f) X ≤
      (B ∩ X).card * (3*r) := by
    have hi (a : ℕ) (_ : a ∈ S) : (watching P A i D f a ∩ X).card ≤ 3*r :=
      (card_le_card inter_subset_left).trans ((card_filter_le A _).trans_eq hna)
    have hh := sum_le_sum hi
    rw [sum_const_nat (m := 3*r) (fun _ _ => rfl)] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hS)
  have hq' := hq.trans (Nat.mul_le_mul_left _ hcount)
  rw [card_range,hn'] at hq'
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 3*r)
  unfold factor
  linarith only [hq']


structure ArcEnough (D r : ℕ) : Prop where
  pos : 0 < D
  count : 512 ≤ r
  obs : linearLimit 6 4 (budget (256*D)) < 6*r
  five : factor (256*D) * 5 ≤ 2*r

theorem off_arc (hp : Regular P) (hf : Full P X) (ha : A ⊆ P) (hb : B ⊆ X)
    (hc : ∀ x ∈ A, ∀ y ∈ B, faced P i (i+D*r) d x y)
    (hnb : 7*r ≤ B.card) (hn : ArcEnough D r) : (A \ X).card < 3*r := by
  by_contra! hh
  obtain ⟨g,hg⟩ := pick_track hp hf hb
  have hb' : 3*r ≤ (B ∩ track P X g).card := by have := hn.count;omega
  obtain ⟨A',ha',hA⟩ := exists_subset_card_eq hh
  obtain ⟨B',hb',hB⟩ := exists_subset_card_eq hb'
  have h₀ : A' ⊆ P := (ha'.trans sdiff_subset).trans ha
  have h₁ : B' ⊆ P := ((hb'.trans inter_subset_left).trans hb).trans hf.sub
  obtain ⟨Y,hY,hQ,_,⟨x,hx⟩,hsize⟩ := arc_gain hp h₀ h₁
    (fun _ hy => (on_track.mp (mem_inter.mp (hb' hy)).2).2) hA hB (d:=d)
    (fun _ hx _ hy => hc _ (mem_sdiff.mp (ha' hx)).1 _ (mem_inter.mp (hb' hy)).1)
    hn.count hn.pos hn.obs
  obtain ⟨Z,hZ,hy⟩ := extend (hY.trans (union_subset h₀ h₁)) hQ
  have hpos : 0 < factor (256*D) := by
    by_contra! h
    rw [show factor (256*D) = 0 by omega,zero_mul] at hsize
    have := hn.count
    omega
  have he : X = Z := hf.same hp.gen hZ
    ((Nat.le_of_mul_le_mul_left (hn.five.trans hsize) hpos).trans
      (card_le_card (inter_subset_inter ((hb'.trans inter_subset_left).trans hb) hy)))
  exact (mem_sdiff.mp (ha' (mem_inter.mp hx).1)).2 (he.symm ▸ hy (mem_inter.mp hx).2)


end Directions.Wiring.Sectors
