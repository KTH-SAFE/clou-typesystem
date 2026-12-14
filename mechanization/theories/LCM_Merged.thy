theory LCM_Merged
  imports LCM_Soundness
begin

section \<open>A merged typing, for comparison\<close>

text \<open>The merged rules let the value of an event also take the type of its
  address and of its guard. The observation rules are unchanged and read the
  merged event types.\<close>

subsection \<open>Merged event typing\<close>

inductive mtypesA ::
    "'e graph \<Rightarrow> 'e base_labels \<Rightarrow> 'e \<Rightarrow> label \<Rightarrow> bool"
    ("_,_ \<turnstile>MA _ : _" [60,60,60,60] 61)
where
  MBaseA:
    "l \<le> fst (base_val \<beta> e) \<Longrightarrow>
     G, \<beta> \<turnstile>MA e : l"
| MRFA:
    "(w, r) \<in> rf G \<Longrightarrow>
     G, \<beta> \<turnstile>MA w : l \<Longrightarrow>
     G, \<beta> \<turnstile>MA r : l"
| MDataA:
    "(x, y) \<in> data G \<Longrightarrow>
     G, \<beta> \<turnstile>MA x : l \<Longrightarrow>
     G, \<beta> \<turnstile>MA y : l"
| MAddrBaseA:
    "l \<le> fst (base_addr \<beta> m) \<Longrightarrow>
     G, \<beta> \<turnstile>MA m : l"
| MAddrA:
    "(e, m) \<in> addr G \<Longrightarrow>
     G, \<beta> \<turnstile>MA e : l \<Longrightarrow>
     G, \<beta> \<turnstile>MA m : l"
| MCtrlA:
    "(b, u) \<in> ctrl G \<Longrightarrow>
     (e, b) \<in> data G \<Longrightarrow>
     G, \<beta> \<turnstile>MA e : l \<Longrightarrow>
     G, \<beta> \<turnstile>MA u : l"

inductive mtypesT ::
    "'e graph \<Rightarrow> 'e base_labels \<Rightarrow> 'e \<Rightarrow> label \<Rightarrow> bool"
    ("_,_ \<turnstile>MT _ : _" [60,60,60,60] 61)
where
  MBaseT:
    "l \<le> snd (base_val \<beta> e) \<Longrightarrow>
     G, \<beta> \<turnstile>MT e : l"
| MRFT:
    "(w, r) \<in> rf G \<Longrightarrow>
     G, \<beta> \<turnstile>MT w : l \<Longrightarrow>
     G, \<beta> \<turnstile>MT r : l"
| MDataT:
    "(x, y) \<in> data G \<Longrightarrow>
     G, \<beta> \<turnstile>MT x : l \<Longrightarrow>
     G, \<beta> \<turnstile>MT y : l"
| MT_RFX:
    "(w, r) \<in> rfx G \<Longrightarrow>
     G, \<beta> \<turnstile>MT w : l \<Longrightarrow>
     G, \<beta> \<turnstile>MT r : l"
| MAddrBaseT:
    "l \<le> snd (base_addr \<beta> m) \<Longrightarrow>
     G, \<beta> \<turnstile>MT m : l"
| MAddrT:
    "(e, m) \<in> addr G \<Longrightarrow>
     G, \<beta> \<turnstile>MT e : l \<Longrightarrow>
     G, \<beta> \<turnstile>MT m : l"
| MCtrlT:
    "(b, u) \<in> ctrl G \<Longrightarrow>
     (e, b) \<in> data G \<Longrightarrow>
     G, \<beta> \<turnstile>MT e : l \<Longrightarrow>
     G, \<beta> \<turnstile>MT u : l"

definition mgamma ::
    "'e graph \<Rightarrow> 'e base_labels \<Rightarrow> 'e \<Rightarrow> etype" where
  "mgamma G \<beta> e \<equiv>
     (if G, \<beta> \<turnstile>MA e : High then High else Low,
      if G, \<beta> \<turnstile>MT e : High then High else Low)"

subsection \<open>The merged typing is never below the two-layer typing\<close>

lemma typesA_mtypesA: "G, \<beta> \<turnstile>A e : l \<Longrightarrow> G, \<beta> \<turnstile>MA e : l"
  by (induction rule: typesA.induct) (auto intro: mtypesA.intros)

lemma typesT_mtypesT: "G, \<beta> \<turnstile>T e : l \<Longrightarrow> G, \<beta> \<turnstile>MT e : l"
  by (induction rule: typesT.induct) (auto intro: mtypesT.intros)

theorem gamma_star_le_mgamma:
  "fst (\<Gamma>* G \<beta> e) \<le> fst (mgamma G \<beta> e)"
  "snd (\<Gamma>* G \<beta> e) \<le> snd (mgamma G \<beta> e)"
  by (auto simp: gamma_star_def least_arch_def least_tgt_def mgamma_def
           dest: typesA_mtypesA typesT_mtypesT)

subsection \<open>Merged observation typing\<close>

inductive mobs_types ::
    "'e graph \<Rightarrow> 'e base_labels \<Rightarrow> 'e view_fn \<Rightarrow>
     'e obs \<Rightarrow> etype \<Rightarrow> bool"
where
  MOVal:
    "mobs_types G \<beta> V (ValObs e) (mgamma G \<beta> e)"
| MOAddrBase:
    "mobs_types G \<beta> V (AddrObs m) (base_addr \<beta> m)"
| MOAddr:
    "(e, m) \<in> addr G \<Longrightarrow>
     mobs_types G \<beta> V (AddrObs m) (mgamma G \<beta> e)"
| MOStore:
    "(e, w) \<in> data G \<Longrightarrow>
     mobs_types G \<beta> V (StoreObs w) (mgamma G \<beta> e)"
| MOPred:
    "(e, b) \<in> data G \<Longrightarrow>
     mobs_types G \<beta> V (PredObs b) (mgamma G \<beta> e)"
| MOCtrl:
    "(b, u) \<in> ctrl G \<Longrightarrow>
     mobs_types G \<beta> V (PredObs b) \<tau> \<Longrightarrow>
     mobs_types G \<beta> V (CtrlObs u) \<tau>"
| MOExport:
    "V \<chi> = ob \<Longrightarrow>
     mobs_types G \<beta> V ob \<tau> \<Longrightarrow>
     mobs_types G \<beta> V (TxObs \<chi>) \<tau>"

definition mobs_ty ::
    "'e graph \<Rightarrow> 'e base_labels \<Rightarrow> 'e view_fn \<Rightarrow> 'e obs \<Rightarrow> etype"
  where
  "mobs_ty G \<beta> V ob \<equiv>
     (if \<exists>\<tau>. mobs_types G \<beta> V ob \<tau> \<and> fst \<tau> = High then High else Low,
      if \<exists>\<tau>. mobs_types G \<beta> V ob \<tau> \<and> snd \<tau> = High then High else Low)"

text \<open>Every two-layer derivation has a merged one with a type at least as high.\<close>

lemma obs_types_mobs_types:
  "G, \<beta>, V \<turnstile>O ob : \<tau> \<Longrightarrow>
   \<exists>\<tau>'. mobs_types G \<beta> V ob \<tau>' \<and> fst \<tau> \<le> fst \<tau>' \<and> snd \<tau> \<le> snd \<tau>'"
proof (induction rule: obs_types.induct)
  case (OVal G \<beta> V e)
  show ?case
    using mobs_types.MOVal[of G \<beta> V e] gamma_star_le_mgamma[of G \<beta> e] by blast
next
  case (OAddrBase G \<beta> V m)
  show ?case
    using mobs_types.MOAddrBase[of G \<beta> V m] by blast
next
  case (OAddr e m G \<beta> V)
  then show ?case
    using mobs_types.MOAddr[of e m G \<beta> V] gamma_star_le_mgamma[of G \<beta> e] by blast
next
  case (OStore e w G \<beta> V)
  then show ?case
    using mobs_types.MOStore[of e w G \<beta> V] gamma_star_le_mgamma[of G \<beta> e] by blast
next
  case (OPred e b G \<beta> V)
  then show ?case
    using mobs_types.MOPred[of e b G \<beta> V] gamma_star_le_mgamma[of G \<beta> e] by blast
next
  case (OCtrl b u G \<beta> V \<tau>)
  then show ?case
    by (blast intro: mobs_types.MOCtrl)
next
  case (OExport V \<chi> ob G \<beta> \<tau>)
  then show ?case
    by (blast intro: mobs_types.MOExport)
qed

theorem obs_ty_le_mobs_ty:
  "fst (obs_ty G \<beta> V ob) \<le> fst (mobs_ty G \<beta> V ob)"
  "snd (obs_ty G \<beta> V ob) \<le> snd (mobs_ty G \<beta> V ob)"
proof -
  show "fst (obs_ty G \<beta> V ob) \<le> fst (mobs_ty G \<beta> V ob)"
  proof (cases "\<exists>\<tau>. G, \<beta>, V \<turnstile>O ob : \<tau> \<and> fst \<tau> = High")
    case True
    then obtain \<tau> where "G, \<beta>, V \<turnstile>O ob : \<tau>" "fst \<tau> = High" by blast
    then obtain \<tau>' where "mobs_types G \<beta> V ob \<tau>'" "fst \<tau>' = High"
      using obs_types_mobs_types[of G \<beta> V ob \<tau>] by auto
    then have "\<exists>\<tau>. mobs_types G \<beta> V ob \<tau> \<and> fst \<tau> = High" by blast
    then have "fst (mobs_ty G \<beta> V ob) = High" by (simp add: mobs_ty_def)
    then show ?thesis by simp
  next
    case False
    then show ?thesis by (simp add: obs_ty_def obs_type_arch_def)
  qed
  show "snd (obs_ty G \<beta> V ob) \<le> snd (mobs_ty G \<beta> V ob)"
  proof (cases "\<exists>\<tau>. G, \<beta>, V \<turnstile>O ob : \<tau> \<and> snd \<tau> = High")
    case True
    then obtain \<tau> where "G, \<beta>, V \<turnstile>O ob : \<tau>" "snd \<tau> = High" by blast
    then obtain \<tau>' where "mobs_types G \<beta> V ob \<tau>'" "snd \<tau>' = High"
      using obs_types_mobs_types[of G \<beta> V ob \<tau>] by auto
    then have "\<exists>\<tau>. mobs_types G \<beta> V ob \<tau> \<and> snd \<tau> = High" by blast
    then have "snd (mobs_ty G \<beta> V ob) = High" by (simp add: mobs_ty_def)
    then show ?thesis by simp
  next
    case False
    then show ?thesis by (simp add: obs_ty_def obs_type_tgt_def)
  qed
qed

subsection \<open>Agreement when address and guard observations are public\<close>

text \<open>If the two-layer typing gives every address and guard observation the type
  \<open>LL\<close>, the merged rules derive nothing new.\<close>

definition addr_guard_public ::
    "'e graph \<Rightarrow> 'e base_labels \<Rightarrow> 'e view_fn \<Rightarrow> bool" where
  "addr_guard_public G \<beta> V \<equiv>
     \<forall>e. obs_ty G \<beta> V (AddrObs e) = LL \<and> obs_ty G \<beta> V (CtrlObs e) = LL"

lemma obs_ty_LL_D:
  assumes ty: "obs_ty G \<beta> V ob = LL" and d: "G, \<beta>, V \<turnstile>O ob : \<tau>"
  shows "\<tau> = LL"
proof -
  have a: "fst \<tau> \<noteq> High"
  proof
    assume "fst \<tau> = High"
    with d have "\<exists>\<tau>. G, \<beta>, V \<turnstile>O ob : \<tau> \<and> fst \<tau> = High" by blast
    then have "obs_type_arch G \<beta> V ob = High" by (simp add: obs_type_arch_def)
    with ty show False by (simp add: obs_ty_def)
  qed
  have t: "snd \<tau> \<noteq> High"
  proof
    assume "snd \<tau> = High"
    with d have "\<exists>\<tau>. G, \<beta>, V \<turnstile>O ob : \<tau> \<and> snd \<tau> = High" by blast
    then have "obs_type_tgt G \<beta> V ob = High" by (simp add: obs_type_tgt_def)
    with ty show False by (simp add: obs_ty_def)
  qed
  from a t show ?thesis by (cases \<tau>; cases "fst \<tau>"; cases "snd \<tau>") auto
qed

lemma gamma_star_LL_D:
  assumes "\<Gamma>* G \<beta> e = LL"
  shows "\<not> G, \<beta> \<turnstile>A e : High" "\<not> G, \<beta> \<turnstile>T e : High"
  using assms by (auto simp: gamma_star_def least_arch_def least_tgt_def split: if_splits)

lemma public_addr_base:
  assumes "addr_guard_public G \<beta> V"
  shows "base_addr \<beta> m = LL"
proof -
  have "obs_ty G \<beta> V (AddrObs m) = LL" using assms by (simp add: addr_guard_public_def)
  then show ?thesis by (rule obs_ty_LL_D) (rule obs_types.OAddrBase)
qed

lemma public_addr_pred:
  assumes pub: "addr_guard_public G \<beta> V" and e: "(e, m) \<in> addr G"
  shows "\<not> G, \<beta> \<turnstile>A e : High" "\<not> G, \<beta> \<turnstile>T e : High"
proof -
  have "obs_ty G \<beta> V (AddrObs m) = LL" using pub by (simp add: addr_guard_public_def)
  then have "\<Gamma>* G \<beta> e = LL" by (rule obs_ty_LL_D) (rule obs_types.OAddr[OF e])
  then show "\<not> G, \<beta> \<turnstile>A e : High" "\<not> G, \<beta> \<turnstile>T e : High"
    by (rule gamma_star_LL_D)+
qed

lemma public_guard_pred:
  assumes pub: "addr_guard_public G \<beta> V" and c: "(b, u) \<in> ctrl G" and d: "(e, b) \<in> data G"
  shows "\<not> G, \<beta> \<turnstile>A e : High" "\<not> G, \<beta> \<turnstile>T e : High"
proof -
  have p: "G, \<beta>, V \<turnstile>O PredObs b : \<Gamma>* G \<beta> e" by (rule obs_types.OPred[OF d])
  have "obs_ty G \<beta> V (CtrlObs u) = LL" using pub by (simp add: addr_guard_public_def)
  then have "\<Gamma>* G \<beta> e = LL" by (rule obs_ty_LL_D) (rule obs_types.OCtrl[OF c p])
  then show "\<not> G, \<beta> \<turnstile>A e : High" "\<not> G, \<beta> \<turnstile>T e : High"
    by (rule gamma_star_LL_D)+
qed

lemma label_not_High: "l \<noteq> High \<Longrightarrow> l = Low"
  by (cases l) auto

lemma mtypesA_typesA_aux:
  "G, \<beta> \<turnstile>MA e : l \<Longrightarrow> addr_guard_public G \<beta> V \<Longrightarrow> G, \<beta> \<turnstile>A e : l"
proof (induction rule: mtypesA.induct)
  case (MBaseA l \<beta> e G)
  then show ?case by (blast intro: typesA.BaseA)
next
  case (MRFA w r G \<beta> l)
  then show ?case by (blast intro: typesA.RFA)
next
  case (MDataA x y G \<beta> l)
  then show ?case by (blast intro: typesA.DataA)
next
  case (MAddrBaseA l \<beta> m G)
  from MAddrBaseA.prems have "base_addr \<beta> m = LL" by (rule public_addr_base)
  with MAddrBaseA.hyps have "l = Low" by (cases l) (auto simp: less_eq_label_def)
  then show ?case by (simp add: typesA_Low)
next
  case (MAddrA e m G \<beta> l)
  from MAddrA.IH MAddrA.prems have "G, \<beta> \<turnstile>A e : l" by blast
  moreover have "\<not> G, \<beta> \<turnstile>A e : High"
    using public_addr_pred(1)[OF MAddrA.prems MAddrA.hyps(1)] .
  ultimately have "l = Low" by (cases l) auto
  then show ?case by (simp add: typesA_Low)
next
  case (MCtrlA b u G e \<beta> l)
  from MCtrlA.IH MCtrlA.prems have "G, \<beta> \<turnstile>A e : l" by blast
  moreover have "\<not> G, \<beta> \<turnstile>A e : High"
    using public_guard_pred(1)[OF MCtrlA.prems MCtrlA.hyps(1) MCtrlA.hyps(2)] .
  ultimately have "l = Low" by (cases l) auto
  then show ?case by (simp add: typesA_Low)
qed

lemma mtypesT_typesT_aux:
  "G, \<beta> \<turnstile>MT e : l \<Longrightarrow> addr_guard_public G \<beta> V \<Longrightarrow> G, \<beta> \<turnstile>T e : l"
proof (induction rule: mtypesT.induct)
  case (MBaseT l \<beta> e G)
  then show ?case by (blast intro: typesT.BaseT)
next
  case (MRFT w r G \<beta> l)
  then show ?case by (blast intro: typesT.RFT)
next
  case (MDataT x y G \<beta> l)
  then show ?case by (blast intro: typesT.DataT)
next
  case (MT_RFX w r G \<beta> l)
  then show ?case by (blast intro: typesT.T_RFX)
next
  case (MAddrBaseT l \<beta> m G)
  from MAddrBaseT.prems have "base_addr \<beta> m = LL" by (rule public_addr_base)
  with MAddrBaseT.hyps have "l = Low" by (cases l) (auto simp: less_eq_label_def)
  then show ?case by (simp add: typesT_Low)
next
  case (MAddrT e m G \<beta> l)
  from MAddrT.IH MAddrT.prems have "G, \<beta> \<turnstile>T e : l" by blast
  moreover have "\<not> G, \<beta> \<turnstile>T e : High"
    using public_addr_pred(2)[OF MAddrT.prems MAddrT.hyps(1)] .
  ultimately have "l = Low" by (cases l) auto
  then show ?case by (simp add: typesT_Low)
next
  case (MCtrlT b u G e \<beta> l)
  from MCtrlT.IH MCtrlT.prems have "G, \<beta> \<turnstile>T e : l" by blast
  moreover have "\<not> G, \<beta> \<turnstile>T e : High"
    using public_guard_pred(2)[OF MCtrlT.prems MCtrlT.hyps(1) MCtrlT.hyps(2)] .
  ultimately have "l = Low" by (cases l) auto
  then show ?case by (simp add: typesT_Low)
qed

theorem mgamma_eq_gamma_star:
  assumes "addr_guard_public G \<beta> V"
  shows "mgamma G \<beta> e = \<Gamma>* G \<beta> e"
  using mtypesA_typesA_aux[OF _ assms, of e High] mtypesT_typesT_aux[OF _ assms, of e High]
        typesA_mtypesA[of G \<beta> e High] typesT_mtypesT[of G \<beta> e High]
  by (auto simp: mgamma_def gamma_star_def least_arch_def least_tgt_def)

lemma mobs_types_obs_types:
  "mobs_types G \<beta> V ob \<tau> \<Longrightarrow> addr_guard_public G \<beta> V \<Longrightarrow> G, \<beta>, V \<turnstile>O ob : \<tau>"
proof (induction rule: mobs_types.induct)
  case (MOVal G \<beta> V e)
  then show ?case by (simp add: mgamma_eq_gamma_star obs_types.OVal)
next
  case (MOAddrBase G \<beta> V m)
  then show ?case by (simp add: obs_types.OAddrBase)
next
  case (MOAddr e m G \<beta> V)
  then show ?case by (simp add: mgamma_eq_gamma_star obs_types.OAddr)
next
  case (MOStore e w G \<beta> V)
  then show ?case by (simp add: mgamma_eq_gamma_star obs_types.OStore)
next
  case (MOPred e b G \<beta> V)
  then show ?case by (simp add: mgamma_eq_gamma_star obs_types.OPred)
next
  case (MOCtrl b u G \<beta> V \<tau>)
  then show ?case by (blast intro: obs_types.OCtrl)
next
  case (MOExport V \<chi> ob G \<beta> \<tau>)
  then show ?case by (blast intro: obs_types.OExport)
qed

lemma obs_types_mobs_types_public:
  "G, \<beta>, V \<turnstile>O ob : \<tau> \<Longrightarrow> addr_guard_public G \<beta> V \<Longrightarrow> mobs_types G \<beta> V ob \<tau>"
proof (induction rule: obs_types.induct)
  case (OVal G \<beta> V e)
  then show ?case
    using mobs_types.MOVal[of G \<beta> V e] by (simp add: mgamma_eq_gamma_star)
next
  case (OAddrBase G \<beta> V m)
  then show ?case by (simp add: mobs_types.MOAddrBase)
next
  case (OAddr e m G \<beta> V)
  then show ?case
    using mobs_types.MOAddr[of e m G \<beta> V] by (simp add: mgamma_eq_gamma_star)
next
  case (OStore e w G \<beta> V)
  then show ?case
    using mobs_types.MOStore[of e w G \<beta> V] by (simp add: mgamma_eq_gamma_star)
next
  case (OPred e b G \<beta> V)
  then show ?case
    using mobs_types.MOPred[of e b G \<beta> V] by (simp add: mgamma_eq_gamma_star)
next
  case (OCtrl b u G \<beta> V \<tau>)
  then show ?case by (blast intro: mobs_types.MOCtrl)
next
  case (OExport V \<chi> ob G \<beta> \<tau>)
  then show ?case by (blast intro: mobs_types.MOExport)
qed

text \<open>The two systems assign the same type to every observation.\<close>

theorem mobs_ty_eq_obs_ty:
  assumes "addr_guard_public G \<beta> V"
  shows "mobs_ty G \<beta> V ob = obs_ty G \<beta> V ob"
proof -
  have "mobs_types G \<beta> V ob \<tau> \<longleftrightarrow> G, \<beta>, V \<turnstile>O ob : \<tau>" for \<tau>
    using mobs_types_obs_types[OF _ assms] obs_types_mobs_types_public[OF _ assms] by blast
  then show ?thesis
    by (simp add: mobs_ty_def obs_ty_def obs_type_arch_def obs_type_tgt_def)
qed

text \<open>Same verdict: one system types every address and guard observation \<open>LL\<close>
  iff the other does.\<close>

definition maddr_guard_public ::
    "'e graph \<Rightarrow> 'e base_labels \<Rightarrow> 'e view_fn \<Rightarrow> bool" where
  "maddr_guard_public G \<beta> V \<equiv>
     \<forall>e. mobs_ty G \<beta> V (AddrObs e) = LL \<and> mobs_ty G \<beta> V (CtrlObs e) = LL"

lemma etype_LL_below:
  assumes "fst \<tau> \<le> fst \<tau>'" "snd \<tau> \<le> snd \<tau>'" "\<tau>' = LL"
  shows "\<tau> = LL"
  using assms by (cases \<tau>; cases "fst \<tau>"; cases "snd \<tau>") (auto simp: less_eq_label_def)

theorem merged_same_verdict:
  "addr_guard_public G \<beta> V \<longleftrightarrow> maddr_guard_public G \<beta> V"
proof
  assume pub: "addr_guard_public G \<beta> V"
  then show "maddr_guard_public G \<beta> V"
    by (simp add: maddr_guard_public_def mobs_ty_eq_obs_ty[OF pub] addr_guard_public_def)
next
  assume "maddr_guard_public G \<beta> V"
  then have m: "mobs_ty G \<beta> V (AddrObs e) = LL" "mobs_ty G \<beta> V (CtrlObs e) = LL" for e
    by (simp_all add: maddr_guard_public_def)
  have "obs_ty G \<beta> V (AddrObs e) = LL" for e
    using etype_LL_below[OF obs_ty_le_mobs_ty(1) obs_ty_le_mobs_ty(2) m(1)] .
  moreover have "obs_ty G \<beta> V (CtrlObs e) = LL" for e
    using etype_LL_below[OF obs_ty_le_mobs_ty(1) obs_ty_le_mobs_ty(2) m(2)] .
  ultimately show "addr_guard_public G \<beta> V" by (simp add: addr_guard_public_def)
qed

subsection \<open>Containment distinguishes the two systems\<close>

text \<open>A transient-only secret below a guard that is secret in every execution.
  \<open>Key\<close> is read in every execution and decides \<open>Branch\<close>. \<open>Stale\<close> reads a
  secret only transiently, and its value addresses \<open>Probe\<close>.\<close>

datatype guard_event = Key | Branch | Stale | Probe

definition guard_graph :: "guard_event graph" where
  "guard_graph = \<lparr>rf = {}, rfx = {}, data = {(Key, Branch)},
                  addr = {(Stale, Probe)}, ctrl = {(Branch, Stale), (Branch, Probe)}\<rparr>"

definition guard_seeds :: "guard_event base_labels" where
  "guard_seeds = ((\<lambda>e. case e of Key \<Rightarrow> HH | Stale \<Rightarrow> LH | _ \<Rightarrow> LL), (\<lambda>_. LL))"

lemma guard_graph_fields [simp]:
  "rf guard_graph = {}" "rfx guard_graph = {}" "data guard_graph = {(Key, Branch)}"
  "addr guard_graph = {(Stale, Probe)}"
  "ctrl guard_graph = {(Branch, Stale), (Branch, Probe)}"
  by (simp_all add: guard_graph_def)

lemma guard_seed_vals [simp]:
  "base_val guard_seeds Key = HH" "base_val guard_seeds Stale = LH"
  "base_val guard_seeds Branch = LL" "base_val guard_seeds Probe = LL"
  "base_addr guard_seeds e = LL"
  by (simp_all add: guard_seeds_def base_val_def base_addr_def)

lemma guard_stale_not_archA: "\<not> guard_graph, guard_seeds \<turnstile>A Stale : High"
proof
  assume "guard_graph, guard_seeds \<turnstile>A Stale : High"
  then show False by (cases rule: typesA.cases) auto
qed

lemma guard_stale_tgt: "guard_graph, guard_seeds \<turnstile>T Stale : High"
  by (rule typesT.BaseT) simp

lemma guard_stale_two_layer: "\<Gamma>* guard_graph guard_seeds Stale = LH"
  by (simp add: gamma_star_def least_arch_def least_tgt_def
                guard_stale_not_archA guard_stale_tgt)

lemma guard_probe_addr_derivations:
  "obs_types guard_graph guard_seeds V (AddrObs Probe) \<tau> \<longleftrightarrow> \<tau> = LL \<or> \<tau> = LH"
proof
  assume "obs_types guard_graph guard_seeds V (AddrObs Probe) \<tau>"
  then show "\<tau> = LL \<or> \<tau> = LH"
    by (cases rule: obs_types.cases) (auto simp: guard_stale_two_layer)
next
  assume alternatives: "\<tau> = LL \<or> \<tau> = LH"
  have low: "obs_types guard_graph guard_seeds V (AddrObs Probe) LL"
    using obs_types.OAddrBase[of guard_graph guard_seeds V Probe] by simp
  have high: "obs_types guard_graph guard_seeds V (AddrObs Probe) LH"
    using obs_types.OAddr[of Stale Probe guard_graph guard_seeds V]
    by (simp add: guard_stale_two_layer)
  from alternatives low high
  show "obs_types guard_graph guard_seeds V (AddrObs Probe) \<tau>" by auto
qed

text \<open>Under the two-layer rules the probe's address is \<open>LH\<close>, so containment fails.\<close>

theorem guard_two_layer_flags:
  "obs_ty guard_graph guard_seeds V (AddrObs Probe) = LH"
  "\<not> stable (obs_ty guard_graph guard_seeds V (AddrObs Probe))"
  by (simp_all add: obs_ty_def obs_type_arch_def obs_type_tgt_def
                    guard_probe_addr_derivations)

lemma guard_key_merged:
  "guard_graph, guard_seeds \<turnstile>MA Key : High" "guard_graph, guard_seeds \<turnstile>MT Key : High"
  by (rule mtypesA.MBaseA, simp) (rule mtypesT.MBaseT, simp)

lemma guard_stale_merged: "mgamma guard_graph guard_seeds Stale = HH"
proof -
  have "guard_graph, guard_seeds \<turnstile>MA Stale : High"
    by (rule mtypesA.MCtrlA[of Branch Stale _ Key]) (simp_all add: guard_key_merged)
  moreover have "guard_graph, guard_seeds \<turnstile>MT Stale : High"
    by (rule mtypesT.MCtrlT[of Branch Stale _ Key]) (simp_all add: guard_key_merged)
  ultimately show ?thesis by (simp add: mgamma_def)
qed

lemma guard_probe_addr_mderivations:
  "mobs_types guard_graph guard_seeds V (AddrObs Probe) \<tau> \<longleftrightarrow> \<tau> = LL \<or> \<tau> = HH"
proof
  assume "mobs_types guard_graph guard_seeds V (AddrObs Probe) \<tau>"
  then show "\<tau> = LL \<or> \<tau> = HH"
    by (cases rule: mobs_types.cases) (auto simp: guard_stale_merged)
next
  assume alternatives: "\<tau> = LL \<or> \<tau> = HH"
  have low: "mobs_types guard_graph guard_seeds V (AddrObs Probe) LL"
    using mobs_types.MOAddrBase[of guard_graph guard_seeds V Probe] by simp
  have high: "mobs_types guard_graph guard_seeds V (AddrObs Probe) HH"
    using mobs_types.MOAddr[of Stale Probe guard_graph guard_seeds V]
    by (simp add: guard_stale_merged)
  from alternatives low high
  show "mobs_types guard_graph guard_seeds V (AddrObs Probe) \<tau>" by auto
qed

text \<open>Under the merged rules the same observation is \<open>HH\<close>, which is stable.\<close>

theorem guard_merged_accepts:
  "mobs_ty guard_graph guard_seeds V (AddrObs Probe) = HH"
  "stable (mobs_ty guard_graph guard_seeds V (AddrObs Probe))"
  by (simp_all add: mobs_ty_def guard_probe_addr_mderivations)

end
