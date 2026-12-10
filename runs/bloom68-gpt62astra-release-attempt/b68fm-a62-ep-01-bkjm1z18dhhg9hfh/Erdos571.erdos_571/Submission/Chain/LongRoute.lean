import Submission.Chain.LongPrune

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Fresh path realization from a closed class. In shifted mode the first
edge goes from slot 1 to a *new* slot 0, never through the guide pin at 2. -/
namespace SC.Long
open Finset TreeCount
open scoped Classical
noncomputable section

def mirror (j : ℕ) (f : Lab) : Lab := fun i ↦ if i≤j then f (j-i) else 0
@[simp] theorem mirror_at {i j} (h : i≤j) (f : Lab) : mirror j f i=f (j-i) := if_pos h

theorem mirrored_row {H j o f} (hf : f∈paths H j o) : mirror j f∈paths H j (phase j o) := by
  have fit := row_fits hf
  refine canonical_row ⟨?_,?_,?_⟩ (fun x hx ↦ if_neg (by simpa using hx))
  · intro x hx y hy he; simp only [mem_coe,mem_path_verts] at hx hy
    simp only [mirror_at hx,mirror_at hy] at he
    have := fit.1 (mem_path_verts.mpr (Nat.sub_le j x)) (mem_path_verts.mpr (Nat.sub_le j y)) he; omega
  · intro x hx; have hx := mem_path_verts.mp hx; rw [mirror_at hx]
    obtain ⟨hm,hs⟩ := fit.2.1 (j-x) (by simp)
    refine ⟨hm,hs.trans ?_⟩; change phase (j-x) o = phase x (phase j o); rw [phase_add]
    have e : (j-x)%2=(j+x)%2 := by omega
    simp [phase,bit,e]
  · rintro ⟨a,b⟩ he; obtain ⟨ha,rfl⟩ := mem_path_edges.mp he
    simp only [mirror_at (show a≤j by omega),mirror_at (show a+1≤j by omega)]
    exact Or.symm (fit.2.2 (j-(a+1),j-a) (mem_path_edges.mpr ⟨by omega,by omega⟩))

theorem Robust.flip {H j o w T} (h : Robust H j o w T) : Robust H j (phase j o) w (T.image (mirror j)) := by
  refine ⟨fun f hf ↦ ?_,?_,?_⟩
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hf; exact mirrored_row (h.rows hv)
  · intro f hf Q hQ; obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    obtain ⟨g,hg,he,hq⟩ := h.middle v hv Q hQ; have he := ends_agree he
    refine ⟨_,mem_image_of_mem _ hg,?_,?_⟩
    · simp [ends,mirror,he 0 (by simp),he j (by simp)]
    · intro a hp hl; rw [mirror_at hl.le]; exact hq _ (by omega) (by omega)
  · intro f hf b Q hQ; obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    obtain ⟨g,hg,hfresh,he⟩ := h.reend v hv (!b) Q hQ
    refine ⟨_,mem_image_of_mem _ hg,?_,?_⟩
    · cases b <;> simpa [slot,mirror] using hfresh
    · intro a ha hn; simp only [mirror_at ha]; apply he _ (Nat.sub_le ..)
      cases b <;> simp_all [slot] <;> omega

theorem mirror_card {H j o w T} (h : Robust H j o w T) : (T.image (mirror j)).card=T.card := by
  apply card_image_of_injOn; intro f hf g hg e; funext i; by_cases hi : i≤j
  · have he := congrFun e (j-i); simp only [mirror_at (Nat.sub_le ..),Nat.sub_sub_self hi] at he; exact he
  · exact (row_off (h.rows hf) (by simpa using hi)).trans (row_off (h.rows hg) (by simpa using hi)).symm

theorem adj_info {H : Host} {x y} (h : H.Adj x y) : x∈H.verts ∧ y∈H.verts ∧ H.side y = !H.side x := by
  rcases h with he|he <;> obtain ⟨hx,hy,hs,ht⟩ := H.valid _ he <;> simp_all

theorem adj_ne {H : Host} {x y} (h : H.Adj x y) : x≠y := by
  intro e; subst y; have := (adj_info h).2.2; cases he : H.side x <;> simp [he] at this

structure Line (H : Host) (n : ℕ) (f : Lab) : Prop where
  inj : ∀ a≤n, ∀ b≤n, f a=f b → a=b
  mem : ∀ a≤n, f a∈H.verts
  edge : ∀ a<n, H.Adj (f a) (f (a+1))

theorem Line.of_row {H n o f} (h : f∈paths H n o) : Line H n f := by
  have hf := row_fits h
  exact ⟨fun _ ha _ hb ↦ hf.1 (mem_path_verts.mpr ha) (mem_path_verts.mpr hb),
    fun _ ha ↦ (hf.2.1 _ (mem_path_verts.mpr ha)).1,fun a ha ↦ hf.2.2 (a,a+1) (by simp [ha])⟩

theorem line_color {H n f} (h : Line H n f) (a) (ha : a≤n) : H.side (f a)=phase a (H.side (f 0)) := by
  induction a with
  | zero => simp
  | succ a ih => rw [(adj_info (h.edge a (by omega))).2.2,ih (by omega),← phase_add a 1]; simp [phase,bit]

/-- The forbidden set constrains only the interior; either specified endpoint
may itself have been reserved. -/
def Reach (H : Host) (n x z : ℕ) (Q : Finset ℕ) := ∃ f, Line H n f ∧ f 0=x ∧ f n=z ∧
  ∀ a, 0<a → a<n → f a ∉ Q

theorem Reach.swap {H n x z Q} (h : Reach H n x z Q) : Reach H n z x Q := by
  obtain ⟨f,h,e0,en,hq⟩ := h
  refine ⟨mirror n f,⟨?_,?_,?_⟩,by simp [mirror,en],by simp [mirror,e0],?_⟩
  · intro a ha b hb eq; simp only [mirror_at ha,mirror_at hb] at eq
    have := h.inj _ (Nat.sub_le ..) _ (Nat.sub_le ..) eq; omega
  · intro a ha; rw [mirror_at ha]; exact h.mem _ (Nat.sub_le ..)
  · intro a ha; simp only [mirror_at ha.le,mirror_at (show a+1≤n by omega)]
    simpa only [show n-(a+1)+1=n-a by omega] using adj_swap (h.edge (n-(a+1)) (by omega))
  · intro a h0 ha; rw [mirror_at ha.le]; exact hq _ (by omega) (by omega)

theorem Reach.snoc {H n x y z Q} (h : Reach H n x y (insert z Q)) (e : H.Adj y z)
    (hn : x≠z) (hy : y∉Q) : Reach H (n+1) x z Q := by
  obtain ⟨f,h,h0,hn',hq⟩ := h
  have fresh (i) (hi : i≤n) : f i ≠ z := by
    by_cases e₀ : i=0
    · simpa [e₀,h0] using hn
    by_cases e₁ : i=n
    · simpa [e₁,hn'] using adj_ne e
    exact fun eq ↦ hq i (by omega) (by omega) (mem_insert.mpr (Or.inl eq))
  let g i := if i≤n then f i else z
  refine ⟨g,⟨?_,?_,?_⟩,by simp [g,h0],by simp [g],?_⟩
  · intro a ha b hb eq; by_cases ea : a≤n <;> by_cases eb : b≤n <;> simp only [g,ea,eb,if_false,if_true] at eq
    · exact h.inj _ ea _ eb eq
    · exact (fresh a ea eq).elim
    · exact (fresh b eb eq.symm).elim
    · omega
  · intro a _; dsimp [g]; split <;> rename_i ha
    · exact h.mem _ ha
    · exact (adj_info e).2.1
  · intro a ha; by_cases en : a=n
    · simpa [g,en,hn'] using e
    simpa [g,show a≤n by omega,show a+1≤n by omega] using h.edge a (by omega)
  · intro a hp ha; have hle : a≤n := by omega
    simp only [g,if_pos hle]
    by_cases en : a=n
    · simpa [en,hn'] using hy
    exact fun hm ↦ hq _ hp (by omega) (mem_insert_of_mem hm)

theorem Reach.cons {H n x y z Q} (h : Reach H n y z (insert x Q)) (e : H.Adj x y)
    (hn : x≠z) (hy : y∉Q) : Reach H (n+1) x z Q := (h.swap.snoc (Or.symm e) hn.symm hy).swap

private theorem rich_edge {H j o w T f} (h : Robust H j o w T) (hf : f∈T) (i) (hi : i<j) : H.Adj (f i) (f (i+1)) :=
  (Line.of_row (h.rows hf)).edge i hi
private theorem rich_ne {H j o w T f} (h : Robust H j o w T) (hf : f∈T) {a b} (ha : a≤j) (hb : b≤j) (hn : a≠b) : f a≠f b :=
  fun eq ↦ hn ((Line.of_row (h.rows hf)).inj a ha b hb eq)

/-- One two-step detour: sample a fresh far parent and then a fresh far end.
Recurse *inside* this detour, forbidding the two saved vertices. -/
theorem reach_even {H j o w T} (h : Robust H j o w T) (hj : 3≤j) (g : ℕ) {f Q}
    (hf : f∈T) (hw : Q.card + 2*g ≤ w) : Reach H (j+2*g) (f 0) (f j) Q := by
  induction g generalizing f Q with
  | zero =>
    obtain ⟨v,hv,he,hq⟩ := h.middle f hf Q (by omega)
    simpa using (show Reach H j (f 0) (f j) Q from
      ⟨v,Line.of_row (h.rows hv),congrArg Prod.fst he,congrArg Prod.snd he,hq⟩)
  | succ g ih =>
    obtain ⟨v,hv,he,hq⟩ := h.middle f hf Q (by omega)
    have h0 : v 0=f 0 := congrArg Prod.fst he; have hJ : v j=f j := congrArg Prod.snd he
    let p := v (j-1); let Z := insert p (insert (f j) Q)
    have hz : Z.card≤Q.card+2 := (card_insert_le ..).trans (Nat.add_le_add_right (card_insert_le ..) 1)
    obtain ⟨u,hu,huq,huv⟩ := h.reend v hv true Z (by omega)
    change u j ∉ Z at huq
    have u0 : u 0=f 0 := (huv 0 (by omega) (by simp [slot]; omega)).trans h0
    have up : u (j-1)=p := huv _ (Nat.sub_le ..) (by simp [slot]; omega)
    have hpQ : p∉Q := hq _ (by omega) (by omega)
    have ex : f 0 ≠ p := h0 ▸ rich_ne h hv (by omega) (Nat.sub_le ..) (by omega)
    have last (v : Lab) (hv : v∈T) : H.Adj (v (j-1)) (v j) := by
      simpa only [Nat.sub_add_cancel (by omega : 1≤j)] using rich_edge h hv (j-1) (by omega)
    have eu := last u hu; rw [up] at eu; have ev := last v hv; rw [hJ] at ev
    have innerRoute := ih hu (show Z.card+2*g≤w by omega); rw [u0] at innerRoute
    have r := innerRoute.snoc (Or.symm eu) ex (fun hm ↦ huq (mem_insert_of_mem hm))
    simpa only [show j+2*(g+1)=j+2*g+1+1 by omega] using r.snoc ev (rich_ne h hf (by omega) le_rfl (by omega)) hpQ

private theorem reach_far {H j o w T} (h : Robust H j o w T) (hj : 3≤j) (g τ : ℕ) (ht : τ≤1) {f Q}
    (hf : f∈T) (hw : Q.card+2*g+1≤w) : Reach H (j+2*g+τ) (f 0) (f (j-τ)) Q := by
  rcases (show τ=0 ∨ τ=1 by omega) with rfl|rfl
  · simpa using reach_even h hj g hf (by omega : Q.card+2*g≤w)
  let z := f (j-1); let Z := insert z Q
  have hz : Z.card≤Q.card+1 := card_insert_le ..
  obtain ⟨v,hv,hq,he⟩ := h.reend f hf true Z (by omega)
  have h0 := he 0 (by omega) (by simp [slot]; omega)
  have hp := he (j-1) (Nat.sub_le ..) (by simp [slot]; omega)
  have ej : H.Adj (v j) z := by
    simpa only [hp,Nat.sub_add_cancel (by omega : 1≤j)] using adj_swap (rich_edge h hv (j-1) (by omega))
  have r := reach_even h hj g hv (show Z.card+2*g≤w by omega); rw [h0] at r
  exact r.snoc ej (rich_ne h hf (by omega) (by omega) (by omega)) (fun hm ↦ hq (mem_insert_of_mem hm))

/-- Both parity flags and arbitrary extra pairs of steps. Only the selected
socket and selected tip of the seed survive as required incidences. -/
theorem realize {H j o w T} (h : Robust H j o w T) (hj : 3≤j) {s L : ℕ} (hs : s≤1)
    (hL : j+s≤L) {f Q} (hf : f∈T) (hw : Q.card+L+2≤w) :
    Reach H L (f s) (f (j-(L-j-s)%2)) Q := by
  let g := (L-j-s)/2; let τ := (L-j-s)%2
  have hτ : τ≤1 := by dsimp [τ]; omega
  have len : j+2*g+τ+s=L := by dsimp [g,τ]; omega
  rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
  · have r := reach_far h hj g τ hτ hf (show Q.card+2*g+1≤w by omega)
    change Reach H L (f 0) (f (j-τ)) Q
    rwa [← len]
  let y := f 1; let Z := insert y Q
  have hz : Z.card≤Q.card+1 := card_insert_le ..
  obtain ⟨v,hv,hq,he⟩ := h.reend f hf false Z (by omega)
  have hy := he 1 (by omega) (by simp [slot])
  have ht := he (j-τ) (Nat.sub_le ..) (by change j-τ≠0; omega)
  have e : H.Adj y (v 0) := by simpa only [hy] using adj_swap (rich_edge h hv 0 (by omega))
  have r := reach_far h hj g τ hτ hv (show Z.card+2*g+1≤w by omega); rw [ht] at r
  change Reach H L y (f (j-τ)) Q; rw [← len]
  exact r.cons e (rich_ne h hf (by omega) (Nat.sub_le ..) (by omega)) (fun hm ↦ hq (mem_insert_of_mem hm))

end
end SC.Long
