import Mathlib
namespace HNMonodromy
open Set Metric
abbrev Word6 := Fin 6 → Fin 3
def valid (p : Word6) : Prop := ∀ i, p i ≠ p (i+1) ∧
    ¬ (p i = 0 ∧ p (i+3) = 1) ∧ ¬ (p i = 1 ∧ p (i+3) = 0)
instance (p : Word6) : Decidable (valid p) := by unfold valid; infer_instance
def near (p q : Word6) : Prop := ∀ i,
    (p i ≠ 2 → p i ≠ q (i+1) ∧ p i ≠ q (i+5)) ∧
    ¬ (p i = 0 ∧ q (i+3) = 1) ∧ ¬ (p i = 1 ∧ q (i+3) = 0)
instance (p q : Word6) : Decidable (near p q) := by unfold near; infer_instance
def rot (p : Word6) (i : Fin 6) : Fin 3 := p (i+1)
def code (p : Word6) := (p 0).val + 3*((p 1).val + 3*((p 2).val +
    3*((p 3).val + 3*((p 4).val + 3*(p 5).val))))
def tag (p : Word6) : Nat :=
  if code p ∈ [546,555,636,547,637,550,582,520,312,628,142,556,624,627] then 0
  else if code p ∈ [455,452,182,290,194,428,426,209,416,104,212,185,425,208] then 1
  else code p + 2
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def decode (n : ℕ) (i : Fin 6) : Fin 3 := ⟨n / (3^i.val) % 3, Nat.mod_lt _ (by decide)⟩
private theorem decode_self : ∀ p : Word6, decode (code p) = p := by decide +kernel
def goodCodes := [546,555,636,547,637,550,582,520,312,628,142,556,624,627,
  455,452,182,290,194,428,426,209,416,104,212,185,425,208,588,420,532,196,308,140]
private theorem mem_good : ∀ p : Word6, valid p → code p ∈ goodCodes := by decide +kernel
private theorem tag_stable {p q : Word6} (hp : valid p) (hq : valid q) (h : near p q) :
    tag p = tag q := by
  have H : goodCodes.all (fun n => goodCodes.all (fun m => decide
      (near (decode n) (decode m) → tag (decode n) = tag (decode m)))) := by decide +kernel
  have h' := List.all_eq_true.mp ((List.all_eq_true.mp H) (code p) (mem_good p hp))
    (code q) (mem_good q hq)
  rw [decode_self, decode_self] at h'
  exact (of_decide_eq_true h') h
private theorem tag_moves : ∀ p : Word6, valid p → tag (rot p) ≠ tag p := by decide +kernel

theorem dense_label_constant {X L : Type*} [MetricSpace X] [PreconnectedSpace X]
    {K : Set X} (hd : Dense K) (f : X → L) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ x ∈ K, ∀ y ∈ K, dist x y < ε → f x = f y)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : f x = f y := by
  classical
  let ballSet (p : X → Prop) := ⋃ t ∈ K, ⋃ (_ : p t), ball t (ε/2)
  have op (p : X → Prop) : IsOpen (ballSet p) := isOpen_iUnion (fun _ => isOpen_iUnion
    (fun _ => isOpen_iUnion (fun _ => isOpen_ball)))
  let A := ballSet (fun t => f t = f x)
  let B := ballSet (fun t => f t ≠ f x)
  have non : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    intro z hza hzb
    simp only [A, B, ballSet, mem_iUnion, mem_ball] at hza hzb
    obtain ⟨s,hs,eqs,ds⟩ := hza
    obtain ⟨t,ht,net,dt⟩ := hzb
    exact net ((hc s hs t ht (by linarith [dist_triangle s z t, dist_comm s z])).symm.trans eqs)
  have he' : 0 < ε/2 := by positivity
  have cov : (univ : Set X) ⊆ A ∪ B := by
    intro z _
    obtain ⟨t,ht,dt⟩ := hd.exists_dist_lt z he'
    by_cases hh : f t = f x
    · left; simp only [A, ballSet, mem_iUnion, mem_ball]; exact ⟨t,ht,hh,dt⟩
    · right; simp only [B, ballSet, mem_iUnion, mem_ball]; exact ⟨t,ht,hh,dt⟩
  have start : x ∈ A := by simp only [A, ballSet, mem_iUnion, mem_ball]; exact ⟨x,hx,rfl,by simpa using he'⟩
  have whole := isPreconnected_univ.subset_left_of_subset_union (op _) (op _) non cov ⟨x,mem_univ _,start⟩
  obtain ⟨s,hs,hes,hds⟩ : ∃ t ∈ K, (f t = f x) ∧ dist y t < ε/2 := by
    simpa only [A,ballSet,mem_iUnion,mem_ball,exists_prop] using whole (mem_univ y)
  exact hes.symm.trans ((hc y hy s hs (by linarith)).symm)

theorem no_word_orbit {K : Set ℝ} (hd : Dense K) (p : ℝ → Word6)
    (hvalid : ∀ t ∈ K, valid (p t)) {ε : ℝ} (he : ε > 0)
    (hclose : ∀ t ∈ K, ∀ s ∈ K, dist t s < ε → near (p t) (p s))
    {t s : ℝ} (ht : t ∈ K) (hs : s ∈ K) (hrot : p s = rot (p t)) : False := by
  have htEq := dense_label_constant hd (fun z => tag (p z)) he
    (fun a ha b hb h => tag_stable (hvalid a ha) (hvalid b hb) (hclose a ha b hb h)) ht hs
  exact tag_moves (p t) (hvalid t ht) (hrot ▸ htEq.symm)
end HNMonodromy
#print axioms HNMonodromy.no_word_orbit

namespace HNMonodromy
open Set Metric

theorem no_closed_words {Z : Type*} [TopologicalSpace Z] [ConnectedSpace Z]
    (F : Word6 → Set Z) (hf : ∀ p, IsClosed (F p)) (hd : Dense (⋃ p, F p))
    (hv : ∀ p, (F p).Nonempty → valid p)
    (hc : ∀ p q, (F p ∩ F q).Nonempty → near p q)
    (hr : ∀ p, (F p).Nonempty → (F (rot p)).Nonempty) : False := by
  classical
  have cov := (isClosed_iUnion_of_finite hf).closure_eq ▸ hd.closure_eq
  obtain ⟨z⟩ : Nonempty Z := inferInstance
  obtain ⟨p,hz⟩ := mem_iUnion.mp (show z ∈ ⋃ p, F p by rw [cov]; trivial)
  let A := (⋃ q : {q : Word6 // tag q = tag p}, F q.val)
  let B := (⋃ q : {q : Word6 // tag q ≠ tag p}, F q.val)
  have hn : tag (rot p) ≠ tag p := tag_moves p (hv p ⟨z,hz⟩)
  obtain ⟨z',hz'⟩ := hr p ⟨z,hz⟩
  have hab : (univ : Set Z) ⊆ A ∪ B := by
    intro a ha
    obtain ⟨q,hq⟩ := mem_iUnion.mp (show a ∈ ⋃ p, F p by rw [cov]; trivial)
    by_cases e : tag q = tag p
    · exact Or.inl (mem_iUnion.mpr ⟨⟨q,e⟩,hq⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨q,e⟩,hq⟩)
  obtain ⟨y,_,yA,yB⟩ := isPreconnected_closed_iff.mp isPreconnected_univ A B
    (isClosed_iUnion_of_finite (fun i => hf i.val)) (isClosed_iUnion_of_finite (fun i => hf i.val)) hab
    ⟨z,mem_univ z,mem_iUnion.mpr ⟨⟨p,rfl⟩,hz⟩⟩ ⟨z',mem_univ _,mem_iUnion.mpr ⟨⟨rot p,hn⟩,hz'⟩⟩
  obtain ⟨q,hq⟩ := mem_iUnion.mp yA
  obtain ⟨r,hrr⟩ := mem_iUnion.mp yB
  exact r.property ((tag_stable (hv _ ⟨y,hq⟩) (hv _ ⟨y,hrr⟩) (hc _ _ ⟨y,hq,hrr⟩)).symm.trans q.property)

theorem no_shell_states {Z : Type*} [TopologicalSpace Z] [ConnectedSpace Z]
    (R : Fin 6 → Z → Z) (hR : ∀ i, Continuous (R i))
    (shift : ∀ t i, R i (R 1 t) = R (i+1) t) (X Y : Set Z) (hX : IsClosed X) (hY : IsClosed Y)
    (hXX : ∀ t i, R i t ∈ X → R (i+1) t ∉ X) (hYY : ∀ t i, R i t ∈ Y → R (i+1) t ∉ Y)
    (hXY : ∀ t i, R i t ∈ X → R (i+3) t ∉ Y) (hYX : ∀ t i, R i t ∈ Y → R (i+3) t ∉ X)
    (hd : Dense {t | ∃ p : Word6, (∀ i, p i ≠ p (i+1)) ∧
      ∀ i, (p i = 0 → R i t ∈ X) ∧ (p i = 1 → R i t ∈ Y)}) : False := by
  classical
  let F (p : Word6) := {t : Z | (∀ i, p i ≠ p (i+1)) ∧
    ∀ i, (p i = 0 → R i t ∈ X) ∧ (p i = 1 → R i t ∈ Y)}
  have hs (p : Word6) : IsClosed (F p) := by
    have c0 (i : Fin 6) : IsClosed {t | p i = 0 → R i t ∈ X} := by
      by_cases h : p i=0
      · simp [h]; exact hX.preimage (hR i)
      · simp [h]
    have c1 (i : Fin 6) : IsClosed {t | p i = 1 → R i t ∈ Y} := by
      by_cases h : p i=1
      · simp [h]; exact hY.preimage (hR i)
      · simp [h]
    by_cases h : ∀ i, p i ≠ p (i+1)
    · have heq : F p = ⋂ i, {t | p i=0 → R i t ∈ X} ∩ {t | p i=1 → R i t ∈ Y} := by
        ext t; simp only [F, mem_ofPred_eq, mem_iInter, mem_inter_iff]; exact ⟨And.right, And.intro h⟩
      rw [heq]; exact isClosed_iInter (fun i => (c0 i).inter (c1 i))
    · simp [F,h]
  apply no_closed_words F hs (hd.mono (fun t ht => by obtain ⟨p,hp⟩ := ht; exact mem_iUnion.mpr ⟨p,hp⟩))
  · rintro p ⟨t,hp⟩ i
    exact ⟨hp.1 i, fun h => hXY t i ((hp.2 i).1 h.1) ((hp.2 _).2 h.2),
      fun h => hYX t i ((hp.2 i).2 h.1) ((hp.2 _).1 h.2)⟩
  · rintro p q ⟨t,hp,hq⟩ i
    have hi : i+5+1=i := by omega
    refine ⟨fun h => ?_, fun h => hXY t i ((hp.2 i).1 h.1) ((hq.2 _).2 h.2),
      fun h => hYX t i ((hp.2 i).2 h.1) ((hq.2 _).1 h.2)⟩
    have hh : p i = 0 ∨ p i = 1 := by omega
    rcases hh with H|H
    · exact ⟨fun e => hXX t i ((hp.2 _).1 H) ((hq.2 _).1 (e.symm.trans H)),
        fun e => hXX t (i+5) ((hq.2 _).1 (e.symm.trans H)) (by rw [hi]; exact (hp.2 i).1 H)⟩
    · exact ⟨fun e => hYY t i ((hp.2 _).2 H) ((hq.2 _).2 (e.symm.trans H)),
        fun e => hYY t (i+5) ((hq.2 _).2 (e.symm.trans H)) (by rw [hi]; exact (hp.2 i).2 H)⟩
  · rintro p ⟨t,hp⟩
    refine ⟨R 1 t,(fun i => ?_),(fun i => ?_)⟩
    · exact hp.1 (i+1)
    · rw [shift]; exact hp.2 (i+1)
end HNMonodromy
#print axioms HNMonodromy.no_shell_states
