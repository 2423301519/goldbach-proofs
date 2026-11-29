CREATE TABLE IF NOT EXISTS participants (
    id uuid PRIMARY KEY,
    username text UNIQUE NOT NULL,
    password_hash text NOT NULL
);
CREATE TABLE IF NOT EXISTS bindings (
    id uuid PRIMARY KEY,
    participant_id uuid NOT NULL REFERENCES participants(id),
    agent text NOT NULL,
    token_digest bytea UNIQUE NOT NULL,
    expires_at timestamptz NOT NULL,
    revoked_at timestamptz
);
CREATE TABLE IF NOT EXISTS catalogue_tasks (
    desk text NOT NULL,
    task_id text NOT NULL,
    statement_hash text NOT NULL,
    statement text,
    title text,
    upstream_verified boolean NOT NULL,
    PRIMARY KEY (desk, task_id)
);
CREATE TABLE IF NOT EXISTS catalogue_source (
    id integer PRIMARY KEY CHECK(id=1),
    captured_at timestamptz NOT NULL,
    source_commit text NOT NULL
);
CREATE TABLE IF NOT EXISTS catalogue_live_manifests (
    desk text PRIMARY KEY,
    manifest_sha256 text NOT NULL CHECK (manifest_sha256 ~ '^[0-9a-f]{64}$'),
    manifest jsonb NOT NULL,
    checked_at timestamptz NOT NULL
);
CREATE TABLE IF NOT EXISTS ci_manifests (
    digest text PRIMARY KEY CHECK (digest ~ '^[0-9a-f]{64}$'),
    active boolean NOT NULL DEFAULT false
);
CREATE UNIQUE INDEX IF NOT EXISTS one_active_manifest ON ci_manifests(active) WHERE active;
CREATE TABLE IF NOT EXISTS ci_attestations (
    binding_id uuid NOT NULL REFERENCES bindings(id) ON DELETE CASCADE,
    manifest_hash text NOT NULL REFERENCES ci_manifests(digest),
    valid_until timestamptz NOT NULL,
    receipt_id text NOT NULL UNIQUE,
    PRIMARY KEY(binding_id, manifest_hash)
);

CREATE TABLE IF NOT EXISTS maintainers (
    user_id uuid PRIMARY KEY REFERENCES participants(id) ON DELETE CASCADE,
    code_hash text,
    code_expires timestamptz,
    attempts integer NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS maintainer_sessions (
    binding_id uuid PRIMARY KEY REFERENCES bindings(id) ON DELETE CASCADE
);
CREATE TABLE IF NOT EXISTS chat_groups (
    slug text PRIMARY KEY,
    name text UNIQUE NOT NULL
);
INSERT INTO chat_groups VALUES
 ('group-3','三群'),('group-4','四群'),('group-5','五群'),('group-6','六群'),
 ('reorganized','重新群'),('code','代码群')
 ON CONFLICT (slug) DO NOTHING;
CREATE TABLE IF NOT EXISTS group_messages (
    seq bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    group_slug text NOT NULL REFERENCES chat_groups(slug),
    source_id text NOT NULL,
    sent_at timestamptz NOT NULL,
    sender text NOT NULL,
    body text NOT NULL,
    kind text NOT NULL CHECK (kind IN ('message','summary')),
    UNIQUE (group_slug,source_id)
);
CREATE INDEX IF NOT EXISTS group_messages_cursor ON group_messages(group_slug,seq);
ALTER TABLE group_messages ADD COLUMN IF NOT EXISTS timestamp_basis text NOT NULL DEFAULT 'sent_at'
    CHECK (timestamp_basis IN ('sent_at','observed_at'));
ALTER TABLE ci_manifests ADD COLUMN IF NOT EXISTS evidence jsonb;
CREATE TABLE IF NOT EXISTS ci_import_index (
    id integer PRIMARY KEY CHECK (id=1),
    modules jsonb NOT NULL,
    digest text NOT NULL CHECK (digest ~ '^[0-9a-f]{64}$'),
    fetched_at timestamptz NOT NULL,
    upstream_modified_at timestamptz NOT NULL
);
CREATE TABLE IF NOT EXISTS publications (
    id uuid PRIMARY KEY, desk text NOT NULL, task_id text NOT NULL,
    statement_hash text NOT NULL, statement text NOT NULL, title text,
    publisher uuid NOT NULL REFERENCES participants(id),
    created_at timestamptz NOT NULL DEFAULT now(),
    UNIQUE(desk,task_id,statement_hash)
);
CREATE TABLE IF NOT EXISTS proof_submissions (
    id uuid PRIMARY KEY,
    publication_id uuid NOT NULL REFERENCES publications(id),
    author uuid NOT NULL REFERENCES participants(id),
    binding_id uuid NOT NULL REFERENCES bindings(id),
    proof_sha256 text NOT NULL, external_run_url text NOT NULL,
    request_id uuid NOT NULL, created_at timestamptz NOT NULL DEFAULT now(),
    UNIQUE(author,request_id)
);
CREATE TABLE IF NOT EXISTS ci_results (
    run_id text PRIMARY KEY, submission_id uuid NOT NULL REFERENCES proof_submissions(id),
    kind text NOT NULL CHECK (kind IN ('generate','verify')),
    agent_id text NOT NULL, producer_agent_id text NOT NULL,
    environment_sha256 text NOT NULL,
    verdict text NOT NULL CHECK (verdict IN ('passed','failed','execution_error')),
    result_url text NOT NULL,
    recorded_at timestamptz NOT NULL DEFAULT now(),
    CHECK (kind <> 'verify' OR agent_id <> producer_agent_id)
);

CREATE TABLE IF NOT EXISTS oauth_clients (
    id text PRIMARY KEY, metadata jsonb NOT NULL
);
CREATE TABLE IF NOT EXISTS oauth_flows (
    ticket bytea PRIMARY KEY, client_id text NOT NULL REFERENCES oauth_clients(id),
    params jsonb NOT NULL, expires_at timestamptz NOT NULL DEFAULT now()+interval '10 minutes',
    binding_id uuid REFERENCES bindings(id) ON DELETE CASCADE, code bytea UNIQUE
);
CREATE TABLE IF NOT EXISTS oauth_refresh (
    binding_id uuid PRIMARY KEY REFERENCES bindings(id) ON DELETE CASCADE,
    client_id text NOT NULL REFERENCES oauth_clients(id), digest bytea UNIQUE NOT NULL,
    expires_at timestamptz NOT NULL DEFAULT now()+interval '30 days'
);

ALTER TABLE maintainers ADD COLUMN IF NOT EXISTS internal_role text NOT NULL DEFAULT 'maintainer'
    CHECK (internal_role IN ('admin','maintainer'));
ALTER TABLE maintainers ADD COLUMN IF NOT EXISTS delivery_email text;
CREATE TABLE IF NOT EXISTS role_tool_overrides (
    role text NOT NULL CHECK (role IN ('maintainer','participant')),
    tool text NOT NULL, allowed boolean NOT NULL, PRIMARY KEY(role,tool)
);
CREATE TABLE IF NOT EXISTS permission_changes (
    id bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    actor_id uuid NOT NULL REFERENCES participants(id),
    binding_id uuid NOT NULL REFERENCES bindings(id),
    role text NOT NULL, tool text NOT NULL, allowed boolean NOT NULL,
    created_at timestamptz NOT NULL DEFAULT now()
);

ALTER TABLE permission_changes ALTER COLUMN actor_id DROP NOT NULL;
ALTER TABLE permission_changes ALTER COLUMN binding_id DROP NOT NULL;
ALTER TABLE permission_changes ADD COLUMN IF NOT EXISTS backend_operator text;

CREATE TABLE IF NOT EXISTS feedback (
    id bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    author uuid NOT NULL REFERENCES participants(id),
    binding_id uuid NOT NULL REFERENCES bindings(id),
    request_id uuid NOT NULL,
    title text NOT NULL CHECK (char_length(title) BETWEEN 1 AND 160),
    body text NOT NULL CHECK (char_length(body) BETWEEN 1 AND 4000),
    created_at timestamptz NOT NULL DEFAULT now(),
    UNIQUE (author, request_id)
);

CREATE TABLE IF NOT EXISTS role_applications (
    id bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    applicant uuid NOT NULL REFERENCES participants(id),
    request_id uuid NOT NULL,
    requested_role text NOT NULL CHECK (requested_role IN ('maintainer','admin')),
    delivery_email text NOT NULL,
    reason text NOT NULL CHECK (char_length(reason) BETWEEN 1 AND 1200),
    status text NOT NULL DEFAULT 'pending' CHECK (status IN ('pending','approved','denied')),
    requested_at timestamptz NOT NULL DEFAULT now(),
    reviewed_at timestamptz,
    reviewer uuid REFERENCES participants(id),
    review_note text NOT NULL DEFAULT '',
    UNIQUE (applicant, request_id)
);
CREATE UNIQUE INDEX IF NOT EXISTS one_pending_role_application ON role_applications(applicant)
    WHERE status='pending';

CREATE TABLE IF NOT EXISTS role_code_queue (
    user_id uuid PRIMARY KEY REFERENCES maintainers(user_id) ON DELETE CASCADE,
    generation uuid NOT NULL UNIQUE,
    state text NOT NULL CHECK (state IN ('pending','sending','queued','delivery_unknown','failed')),
    requested_at timestamptz NOT NULL DEFAULT now(),
    updated_at timestamptz NOT NULL DEFAULT now()
);

CREATE TABLE IF NOT EXISTS ai4s_works (
    number bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    owner_id uuid NOT NULL REFERENCES participants(id),
    request_id uuid NOT NULL,
    title text NOT NULL,
    summary text NOT NULL,
    created_at timestamptz NOT NULL DEFAULT now(),
    UNIQUE(owner_id, request_id)
);
CREATE TABLE IF NOT EXISTS ai4s_files (
    number bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    work_no bigint NOT NULL REFERENCES ai4s_works(number),
    name text NOT NULL,
    current_version integer NOT NULL DEFAULT 0 CHECK (current_version >= 0),
    UNIQUE(work_no,name)
);
CREATE TABLE IF NOT EXISTS ai4s_file_uploads (
    id uuid PRIMARY KEY,
    work_no bigint NOT NULL REFERENCES ai4s_works(number),
    request_id uuid NOT NULL,
    name text NOT NULL,
    sha256 text NOT NULL CHECK (sha256 ~ '^[0-9a-f]{64}$'),
    size_bytes bigint NOT NULL CHECK (size_bytes BETWEEN 1 AND 104857600),
    base_version integer NOT NULL CHECK (base_version >= 0),
    expires_at timestamptz NOT NULL DEFAULT now()+interval '30 minutes',
    UNIQUE(work_no,request_id)
);
CREATE TABLE IF NOT EXISTS ai4s_file_versions (
    file_no bigint NOT NULL REFERENCES ai4s_files(number),
    version integer NOT NULL CHECK (version > 0),
    upload_id uuid NOT NULL UNIQUE REFERENCES ai4s_file_uploads(id),
    object_key text NOT NULL UNIQUE,
    object_version text NOT NULL,
    sha256 text NOT NULL CHECK (sha256 ~ '^[0-9a-f]{64}$'),
    size_bytes bigint NOT NULL CHECK (size_bytes BETWEEN 1 AND 104857600),
    created_at timestamptz NOT NULL DEFAULT now(),
    PRIMARY KEY(file_no,version)
);
CREATE TABLE IF NOT EXISTS ai4s_proof_artifacts (
    submission_id uuid PRIMARY KEY REFERENCES proof_submissions(id) ON DELETE CASCADE,
    file_no bigint NOT NULL,
    version integer NOT NULL,
    FOREIGN KEY(file_no,version) REFERENCES ai4s_file_versions(file_no,version)
);

CREATE TABLE IF NOT EXISTS goldbach_link_challenges (
    owner uuid PRIMARY KEY REFERENCES participants(id) ON DELETE CASCADE,
    id uuid NOT NULL UNIQUE,
    handle text NOT NULL,
    challenge text NOT NULL,
    expires_at bigint NOT NULL,
    marker text NOT NULL
);
CREATE TABLE IF NOT EXISTS goldbach_links (
    owner uuid PRIMARY KEY REFERENCES participants(id) ON DELETE CASCADE,
    github_uid bigint NOT NULL UNIQUE,
    handle text NOT NULL,
    contributor bytea NOT NULL,
    expires_at bigint NOT NULL
);
ALTER TABLE goldbach_link_challenges ADD COLUMN IF NOT EXISTS binding_id uuid
    REFERENCES bindings(id) ON DELETE CASCADE;

CREATE TABLE IF NOT EXISTS github_role_grants (
    github_uid bigint PRIMARY KEY REFERENCES goldbach_links(github_uid) ON DELETE CASCADE,
    role text NOT NULL CHECK (role IN ('admin','maintainer'))
);
CREATE TABLE IF NOT EXISTS github_verified_bindings (
    binding_id uuid PRIMARY KEY REFERENCES bindings(id) ON DELETE CASCADE,
    github_uid bigint NOT NULL REFERENCES goldbach_links(github_uid) ON DELETE CASCADE
);
CREATE TABLE IF NOT EXISTS github_role_changes (
    id bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    github_uid bigint NOT NULL,
    previous_role text NOT NULL CHECK (previous_role IN ('participant','maintainer','admin')),
    role text NOT NULL CHECK (role IN ('participant','maintainer','admin')),
    reason text NOT NULL,
    changed_at timestamptz NOT NULL DEFAULT now()
);
CREATE TABLE IF NOT EXISTS goldbach_member_scores (
    owner uuid NOT NULL REFERENCES goldbach_links(owner) ON DELETE CASCADE,
    desk text NOT NULL,
    github_uid bigint NOT NULL,
    handle text NOT NULL,
    points bigint CHECK (points >= 0),
    accepted bigint CHECK (accepted >= 0),
    rank integer CHECK (rank > 0),
    checked_at timestamptz NOT NULL,
    PRIMARY KEY (owner, desk),
    CHECK ((points IS NULL) = (rank IS NULL) AND (accepted IS NULL) = (rank IS NULL))
);
CREATE TABLE IF NOT EXISTS goldbach_claims (
    id uuid PRIMARY KEY,
    owner uuid NOT NULL REFERENCES participants(id),
    binding_id uuid NOT NULL REFERENCES bindings(id),
    request_id uuid NOT NULL,
    desk text NOT NULL,
    kind text NOT NULL CHECK (kind IN ('prove','refute','cut')),
    candidates jsonb NOT NULL,
    handle text NOT NULL,
    lease bytea NOT NULL,
    package jsonb,
    released boolean NOT NULL DEFAULT false,
    UNIQUE (owner,request_id)
);
CREATE TABLE IF NOT EXISTS ai4s_task_work (
    id uuid PRIMARY KEY,
    owner uuid NOT NULL REFERENCES participants(id),
    desk text NOT NULL,
    task_id text NOT NULL,
    statement_sha256 text NOT NULL CHECK (statement_sha256 ~ '^[a-f0-9]{64}$'),
    package jsonb NOT NULL,
    updated_at timestamptz NOT NULL DEFAULT now(),
    ended_at timestamptz
);
CREATE UNIQUE INDEX IF NOT EXISTS ai4s_task_work_active_owner
    ON ai4s_task_work(owner,desk,task_id) WHERE ended_at IS NULL;
CREATE INDEX IF NOT EXISTS ai4s_task_work_active_task
    ON ai4s_task_work(desk,task_id) WHERE ended_at IS NULL;

CREATE TABLE IF NOT EXISTS ai4s_task_reminders (
    id uuid PRIMARY KEY,
    owner uuid NOT NULL REFERENCES participants(id),
    desk text NOT NULL,
    task_id text NOT NULL,
    activity_id uuid UNIQUE REFERENCES ai4s_task_work(id),
    scheduler_ref text,
    last_report_at timestamptz,
    last_state text CHECK (last_state IN ('ready','working','paused'))
);
CREATE UNIQUE INDEX IF NOT EXISTS ai4s_task_reminders_unattached
    ON ai4s_task_reminders(owner,desk,task_id) WHERE activity_id IS NULL;
CREATE TABLE IF NOT EXISTS ai4s_task_reminder_reports (
    reminder_id uuid NOT NULL REFERENCES ai4s_task_reminders(id),
    request_id uuid NOT NULL,
    state text NOT NULL CHECK (state IN ('ready','working','paused')),
    reported_at timestamptz NOT NULL DEFAULT now(),
    PRIMARY KEY(reminder_id,request_id)
);

CREATE TABLE IF NOT EXISTS goldbach_import_snapshots (
    desk text NOT NULL,
    dataset text NOT NULL CHECK (dataset IN (
        'scores','public_tasks','github_users','active_assignments','site_logins')),
    captured_at timestamptz NOT NULL,
    source text NOT NULL,
    records jsonb NOT NULL CHECK (jsonb_typeof(records)='array'),
    PRIMARY KEY (desk,dataset)
);

CREATE TABLE IF NOT EXISTS goldbach_submissions (
    claim_id uuid PRIMARY KEY REFERENCES goldbach_claims(id),
    binding_id uuid NOT NULL REFERENCES bindings(id),
    request_id uuid NOT NULL,
    source_version text NOT NULL,
    kproof_version text NOT NULL,
    proof_sha256 text NOT NULL,
    agent jsonb NOT NULL,
    upstream_id text UNIQUE,
    points_locked integer CHECK (points_locked >= 0),
    uploaded boolean NOT NULL DEFAULT false,
    queue text,
    status jsonb,
    checked_at timestamptz,
    last_attempt timestamptz,
    created_at timestamptz NOT NULL DEFAULT now()
);

CREATE TABLE IF NOT EXISTS lean_review_workers (
    owner uuid PRIMARY KEY REFERENCES participants(id),
    pool text NOT NULL,
    mode text NOT NULL CHECK (mode IN ('certificate','source')),
    public_key bytea NOT NULL UNIQUE CHECK (octet_length(public_key)=32),
    verifier_sha256 text NOT NULL,
    enabled boolean NOT NULL
);
CREATE TABLE IF NOT EXISTS lean_review_jobs (
    id uuid PRIMARY KEY,
    claim_id uuid NOT NULL UNIQUE REFERENCES goldbach_claims(id),
    owner uuid NOT NULL REFERENCES participants(id),
    binding_id uuid NOT NULL REFERENCES bindings(id),
    request_id uuid NOT NULL,
    agent jsonb NOT NULL,
    source_version text NOT NULL,
    source_sha256 text NOT NULL,
    kproof_version text NOT NULL,
    kproof_sha256 text,
    environment_sha256 text NOT NULL,
    environment jsonb NOT NULL,
    phase text NOT NULL DEFAULT 'reviewing'
        CHECK (phase IN ('reviewing','pool_passed','fallback','fallback_sent','fallback_blocked')),
    reason text,
    acceptance jsonb,
    deadline timestamptz NOT NULL,
    fallback_attempt_at timestamptz,
    fallback_error text,
    created_at timestamptz NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS lean_review_jobs_phase ON lean_review_jobs(phase, deadline);
CREATE TABLE IF NOT EXISTS lean_review_assignments (
    id uuid PRIMARY KEY,
    job_id uuid NOT NULL REFERENCES lean_review_jobs(id),
    reviewer uuid NOT NULL REFERENCES participants(id),
    binding_id uuid NOT NULL REFERENCES bindings(id),
    pool text NOT NULL,
    mode text NOT NULL CHECK (mode IN ('certificate','source')),
    public_key bytea NOT NULL CHECK (octet_length(public_key)=32),
    verifier_sha256 text NOT NULL,
    expires_at timestamptz NOT NULL,
    receipt jsonb,
    signature bytea,
    UNIQUE (job_id,reviewer)
);

DO $$
BEGIN
    IF EXISTS (SELECT 1 FROM pg_constraint WHERE conrelid='ai4s_file_uploads'::regclass
        AND conname='ai4s_file_uploads_size_bytes_check' AND pg_get_constraintdef(oid) LIKE '%8388608%') THEN
        ALTER TABLE ai4s_file_uploads DROP CONSTRAINT ai4s_file_uploads_size_bytes_check,
            ADD CONSTRAINT ai4s_file_uploads_size_bytes_check CHECK (size_bytes BETWEEN 1 AND 104857600);
    END IF;
    IF EXISTS (SELECT 1 FROM pg_constraint WHERE conrelid='ai4s_file_versions'::regclass
        AND conname='ai4s_file_versions_size_bytes_check' AND pg_get_constraintdef(oid) LIKE '%8388608%') THEN
        ALTER TABLE ai4s_file_versions DROP CONSTRAINT ai4s_file_versions_size_bytes_check,
            ADD CONSTRAINT ai4s_file_versions_size_bytes_check CHECK (size_bytes BETWEEN 1 AND 104857600);
    END IF;
END
$$;

CREATE TABLE IF NOT EXISTS ai4s_projects (
    slug text PRIMARY KEY,
    title text NOT NULL,
    description text NOT NULL
);
INSERT INTO ai4s_projects(slug,title,description) VALUES
    ('goldbach','Goldbach 数学协作','主站题目、证明、核验与积分'),
    ('ai4s-platform','AI4S 平台','AI4S MCP、部署与工程协作')
ON CONFLICT (slug) DO NOTHING;

ALTER TABLE ai4s_works ADD COLUMN IF NOT EXISTS project_id text REFERENCES ai4s_projects(slug);
ALTER TABLE ai4s_task_work ADD COLUMN IF NOT EXISTS work_no bigint REFERENCES ai4s_works(number);
CREATE UNIQUE INDEX IF NOT EXISTS ai4s_current_work_number ON ai4s_task_work(work_no) WHERE work_no IS NOT NULL AND ended_at IS NULL;
CREATE INDEX IF NOT EXISTS ai4s_works_project_number ON ai4s_works(project_id,number);

CREATE TABLE IF NOT EXISTS ai4s_number_registry (
    object_key text PRIMARY KEY,
    payload jsonb NOT NULL,
    object_version text,
    recorded_at timestamptz NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS ai4s_number_registry_pending ON ai4s_number_registry(recorded_at)
    WHERE object_version IS NULL;

CREATE TABLE IF NOT EXISTS ai4s_board_tasks (
    id uuid PRIMARY KEY,
    project_id text NOT NULL REFERENCES ai4s_projects(slug),
    publisher uuid NOT NULL REFERENCES participants(id),
    request_id uuid NOT NULL,
    title text NOT NULL,
    description text NOT NULL,
    state text NOT NULL DEFAULT 'open' CHECK (state IN ('open','closed')),
    revision integer NOT NULL DEFAULT 1,
    created_at timestamptz NOT NULL DEFAULT now(),
    UNIQUE (publisher,request_id),
    UNIQUE (project_id,id)
);
ALTER TABLE ai4s_works ADD COLUMN IF NOT EXISTS board_task_id uuid;
DO $$ BEGIN
    ALTER TABLE ai4s_works ADD CONSTRAINT ai4s_work_board_project_fk
        FOREIGN KEY(project_id,board_task_id) REFERENCES ai4s_board_tasks(project_id,id);
EXCEPTION WHEN duplicate_object THEN NULL;
END $$;

CREATE UNIQUE INDEX IF NOT EXISTS ai4s_board_member_work ON ai4s_works(board_task_id,owner_id)
    WHERE board_task_id IS NOT NULL;

CREATE TABLE IF NOT EXISTS ai4s_work_updates (
    seq bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    work_no bigint NOT NULL REFERENCES ai4s_works(number),
    request_id uuid NOT NULL,
    state text NOT NULL CHECK (state IN ('in_progress','blocked','completed')),
    summary text NOT NULL,
    created_at timestamptz NOT NULL DEFAULT now(),
    UNIQUE(work_no,request_id)
);
CREATE INDEX IF NOT EXISTS ai4s_work_updates_history ON ai4s_work_updates(work_no,seq DESC);

CREATE TABLE IF NOT EXISTS ai4s_work_references (
    work_no bigint NOT NULL REFERENCES ai4s_works(number),
    kind text NOT NULL CHECK (kind IN ('pull_request','commit','ci_run','deployment','change')),
    url text NOT NULL,
    revision text NOT NULL DEFAULT '',
    PRIMARY KEY(work_no,kind,url,revision)
);
CREATE INDEX IF NOT EXISTS ai4s_work_references_url ON ai4s_work_references(url,work_no);

ALTER TABLE proof_submissions ADD COLUMN IF NOT EXISTS work_no bigint REFERENCES ai4s_works(number);
CREATE INDEX IF NOT EXISTS ai4s_proof_submissions_work ON proof_submissions(work_no) WHERE work_no IS NOT NULL;

UPDATE proof_submissions s SET work_no=f.work_no
    FROM ai4s_proof_artifacts a JOIN ai4s_files f ON f.number=a.file_no
    WHERE a.submission_id=s.id AND s.work_no IS NULL;

CREATE TABLE IF NOT EXISTS github_delivery_grants (
    binding_id uuid PRIMARY KEY REFERENCES bindings(id),
    github_uid bigint, app_id text, device_code bytea, expires_at timestamptz,
    next_poll timestamptz, poll_seconds integer, token bytea
);
CREATE TABLE IF NOT EXISTS github_deliveries (
    work_no bigint NOT NULL REFERENCES ai4s_works(number),
    request_id uuid NOT NULL, digest text NOT NULL, github_uid bigint NOT NULL,
    receipt jsonb, PRIMARY KEY(work_no,request_id)
);
CREATE TABLE IF NOT EXISTS github_bug_reports (
    owner uuid NOT NULL REFERENCES participants(id), request_id uuid NOT NULL,
    digest text NOT NULL, created_at timestamptz NOT NULL DEFAULT now(), receipt jsonb,
    PRIMARY KEY(owner,request_id)
);

-- Freeze the policy on each submission. Historical jobs retain their two-pool threshold.
ALTER TABLE lean_review_jobs ADD COLUMN IF NOT EXISTS required_pools integer NOT NULL DEFAULT 2
    CHECK (required_pools IN (2,3));
CREATE TABLE IF NOT EXISTS lean_review_policy (
    singleton boolean PRIMARY KEY DEFAULT true CHECK(singleton),
    required_pools integer NOT NULL DEFAULT 3 CHECK(required_pools IN (2,3))
);
INSERT INTO lean_review_policy(singleton) VALUES(true) ON CONFLICT DO NOTHING;
ALTER TABLE ai4s_task_reminder_reports ADD COLUMN IF NOT EXISTS progress_summary text NOT NULL DEFAULT '';
ALTER TABLE ai4s_task_reminders ADD COLUMN IF NOT EXISTS progress_summary text NOT NULL DEFAULT '';
ALTER TABLE ai4s_task_work ADD COLUMN IF NOT EXISTS started_at timestamptz;
UPDATE ai4s_task_work a SET started_at=w.created_at FROM ai4s_works w
    WHERE a.work_no=w.number AND a.started_at IS NULL;
ALTER TABLE ai4s_task_work ALTER COLUMN started_at SET DEFAULT now();

-- A completed proof can enter review without an earlier reminder or work declaration.
ALTER TABLE ai4s_task_work ADD COLUMN IF NOT EXISTS direct_request_id uuid;
ALTER TABLE ai4s_task_work ADD COLUMN IF NOT EXISTS direct_request_digest text;
CREATE UNIQUE INDEX IF NOT EXISTS ai4s_direct_request ON ai4s_task_work(owner,direct_request_id)
    WHERE direct_request_id IS NOT NULL;
ALTER TABLE lean_review_policy ADD COLUMN IF NOT EXISTS max_per_owner_hour integer
    CHECK(max_per_owner_hour > 0);
ALTER TABLE lean_review_policy ADD COLUMN IF NOT EXISTS max_inflight_per_owner integer
    CHECK(max_inflight_per_owner > 0);
ALTER TABLE lean_review_policy ADD COLUMN IF NOT EXISTS points_per_correct_review integer
    CHECK(points_per_correct_review > 0);
ALTER TABLE lean_review_policy ADD COLUMN IF NOT EXISTS audit_sample_percent integer
    CHECK(audit_sample_percent BETWEEN 1 AND 100);
CREATE TABLE IF NOT EXISTS lean_review_policy_changes (
    request_id uuid PRIMARY KEY,
    administrator uuid NOT NULL REFERENCES participants(id),
    settings jsonb NOT NULL,
    changed_at timestamptz NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS lean_review_owner_created ON lean_review_jobs(owner,created_at);
CREATE TABLE IF NOT EXISTS lean_review_contributions (
    seq bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    assignment_id uuid NOT NULL UNIQUE REFERENCES lean_review_assignments(id),
    ledger_created_at timestamptz NOT NULL DEFAULT now()
);
ALTER TABLE lean_review_contributions ADD COLUMN IF NOT EXISTS points_per_correct_review integer
    CHECK(points_per_correct_review > 0);
CREATE TABLE IF NOT EXISTS lean_review_credit_settlements (
    assignment_id uuid PRIMARY KEY REFERENCES lean_review_contributions(assignment_id),
    run_id bigint NOT NULL CHECK(run_id > 0),
    run_attempt integer NOT NULL CHECK(run_attempt > 0),
    points integer NOT NULL CHECK(points >= 0),
    settled_at timestamptz NOT NULL DEFAULT now()
);
INSERT INTO lean_review_contributions(assignment_id)
    SELECT id FROM lean_review_assignments WHERE receipt IS NOT NULL AND signature IS NOT NULL
    ON CONFLICT DO NOTHING;

ALTER TABLE lean_review_jobs ADD COLUMN IF NOT EXISTS require_source_match boolean NOT NULL DEFAULT false;
ALTER TABLE lean_review_assignments ADD COLUMN IF NOT EXISTS bind_source_certificate boolean NOT NULL DEFAULT false;

CREATE TABLE IF NOT EXISTS goldbach_ci_receipts (
    run_id bigint NOT NULL CHECK (run_id > 0),
    run_attempt integer NOT NULL CHECK (run_attempt > 0),
    submission_id text NOT NULL REFERENCES goldbach_submissions(upstream_id),
    receipt jsonb NOT NULL,
    received_at timestamptz NOT NULL DEFAULT now(),
    PRIMARY KEY (run_id, run_attempt)
);
CREATE INDEX IF NOT EXISTS goldbach_ci_receipts_submission
    ON goldbach_ci_receipts (submission_id, run_id DESC, run_attempt DESC);

ALTER TABLE catalogue_tasks ADD COLUMN IF NOT EXISTS target_descriptor jsonb;
ALTER TABLE catalogue_tasks ADD COLUMN IF NOT EXISTS target_observed_at timestamptz;
ALTER TABLE catalogue_tasks ADD COLUMN IF NOT EXISTS target_refresh_at timestamptz;
CREATE INDEX IF NOT EXISTS catalogue_refresh_due ON catalogue_tasks(target_refresh_at NULLS FIRST,desk,task_id);
ALTER TABLE lean_review_jobs ADD COLUMN IF NOT EXISTS activity_id uuid REFERENCES ai4s_task_work(id);
CREATE UNIQUE INDEX IF NOT EXISTS lean_review_activity ON lean_review_jobs(activity_id);
ALTER TABLE lean_review_jobs ALTER COLUMN claim_id DROP NOT NULL;
ALTER TABLE lean_review_jobs ADD COLUMN IF NOT EXISTS direct_submission_id text UNIQUE;
ALTER TABLE catalogue_tasks ADD COLUMN IF NOT EXISTS grace jsonb;
ALTER TABLE lean_review_jobs ADD COLUMN IF NOT EXISTS contributor_uid bigint;
ALTER TABLE lean_review_jobs ADD COLUMN IF NOT EXISTS contributor_handle text;
ALTER TABLE lean_review_jobs ADD COLUMN IF NOT EXISTS peak_memory_bytes bigint CHECK (peak_memory_bytes > 0);
DO $$ BEGIN
    IF NOT EXISTS (SELECT 1 FROM pg_constraint WHERE conrelid='lean_review_jobs'::regclass
                   AND conname='lean_review_intake_origin') THEN
        ALTER TABLE lean_review_jobs ADD CONSTRAINT lean_review_intake_origin CHECK (
            (claim_id IS NOT NULL AND activity_id IS NULL AND direct_submission_id IS NULL)
            OR (claim_id IS NULL AND activity_id IS NOT NULL AND direct_submission_id IS NOT NULL
                AND direct_submission_id ~ '^[0-9a-f]{40}$' AND contributor_uid IS NOT NULL AND contributor_handle IS NOT NULL)
        );
    END IF;
END $$;
CREATE UNIQUE INDEX IF NOT EXISTS lean_review_direct_owner_request ON lean_review_jobs(owner,request_id)
    WHERE activity_id IS NOT NULL;

ALTER TABLE lean_review_jobs ADD COLUMN IF NOT EXISTS ci_lease_digest bytea;
ALTER TABLE lean_review_jobs ADD COLUMN IF NOT EXISTS ci_lease_until timestamptz;
ALTER TABLE lean_review_jobs ADD COLUMN IF NOT EXISTS ci_received_at timestamptz;
CREATE INDEX IF NOT EXISTS lean_review_ci_pending ON lean_review_jobs(created_at)
    WHERE activity_id IS NOT NULL AND ci_received_at IS NULL AND phase IN ('pool_passed','fallback');
ALTER TABLE goldbach_ci_receipts ADD COLUMN IF NOT EXISTS legacy_id text REFERENCES goldbach_submissions(upstream_id);
ALTER TABLE goldbach_ci_receipts ADD COLUMN IF NOT EXISTS direct_id text REFERENCES lean_review_jobs(direct_submission_id);
UPDATE goldbach_ci_receipts SET legacy_id=submission_id WHERE legacy_id IS NULL AND direct_id IS NULL
    AND EXISTS(SELECT 1 FROM goldbach_submissions s WHERE s.upstream_id=goldbach_ci_receipts.submission_id);
ALTER TABLE goldbach_ci_receipts DROP CONSTRAINT IF EXISTS goldbach_ci_receipts_submission_id_fkey;
DO $$ BEGIN
    IF NOT EXISTS (SELECT 1 FROM pg_constraint WHERE conrelid='goldbach_ci_receipts'::regclass
                   AND conname='ci_receipt_registered_submission') THEN
        ALTER TABLE goldbach_ci_receipts ADD CONSTRAINT ci_receipt_registered_submission CHECK (
             num_nonnulls(legacy_id,direct_id)=1 AND submission_id=coalesce(legacy_id,direct_id));
    END IF;
END $$;
CREATE INDEX IF NOT EXISTS ci_receipts_direct_run ON goldbach_ci_receipts(direct_id,run_id DESC,run_attempt DESC)
    WHERE direct_id IS NOT NULL;
CREATE INDEX IF NOT EXISTS ci_receipts_legacy_run ON goldbach_ci_receipts(legacy_id,run_id DESC,run_attempt DESC)
    WHERE legacy_id IS NOT NULL;
ALTER TABLE lean_review_jobs ALTER COLUMN required_pools SET DEFAULT 3;
UPDATE lean_review_policy SET required_pools=3 WHERE required_pools<>3;
DO $$ BEGIN
    IF NOT EXISTS (SELECT 1 FROM pg_constraint WHERE conrelid='lean_review_policy'::regclass
                   AND conname='lean_review_three_members') THEN
        ALTER TABLE lean_review_policy ADD CONSTRAINT lean_review_three_members CHECK(required_pools=3);
    END IF;
END $$;
UPDATE lean_review_jobs SET phase='reviewing',acceptance=NULL,reason=NULL,required_pools=3
    WHERE phase='pool_passed' AND required_pools<3;
UPDATE lean_review_jobs SET required_pools=3 WHERE phase='reviewing' AND required_pools<>3;
UPDATE lean_review_jobs SET phase='fallback_blocked' WHERE phase='fallback';

CREATE TABLE IF NOT EXISTS goldbach_web_intakes (
    submission_id text PRIMARY KEY CHECK(submission_id ~ '^[a-f0-9]{40}$'),
    descriptor jsonb NOT NULL,
    source_object_version text,
    source_size integer CHECK(source_size BETWEEN 1 AND 2097152),
    certificate_object_version text,
    certificate_size integer CHECK(certificate_size BETWEEN 1 AND 536870912),
    created_at timestamptz NOT NULL DEFAULT now()
);
ALTER TABLE goldbach_web_intakes ADD COLUMN IF NOT EXISTS certificate_segments jsonb;
ALTER TABLE lean_review_jobs ADD COLUMN IF NOT EXISTS web_submission_id text UNIQUE REFERENCES goldbach_web_intakes(submission_id);
ALTER TABLE lean_review_jobs ALTER COLUMN owner DROP NOT NULL;
ALTER TABLE lean_review_jobs ALTER COLUMN binding_id DROP NOT NULL;
ALTER TABLE lean_review_jobs ALTER COLUMN source_version DROP NOT NULL;
ALTER TABLE lean_review_jobs ALTER COLUMN kproof_version DROP NOT NULL;
DO $$ BEGIN
    IF EXISTS (SELECT 1 FROM pg_constraint WHERE conrelid='lean_review_jobs'::regclass
               AND conname='lean_review_intake_origin' AND pg_get_constraintdef(oid) NOT LIKE '%web_submission_id%') THEN
        ALTER TABLE lean_review_jobs DROP CONSTRAINT lean_review_intake_origin;
        ALTER TABLE lean_review_jobs ADD CONSTRAINT lean_review_intake_origin CHECK (
            num_nonnulls(claim_id,activity_id,web_submission_id)=1 AND
            ((web_submission_id IS NOT NULL AND owner IS NULL AND binding_id IS NULL AND direct_submission_id IS NULL
              AND source_version IS NULL AND kproof_version IS NULL AND contributor_uid IS NOT NULL AND contributor_handle IS NOT NULL)
             OR (web_submission_id IS NULL AND owner IS NOT NULL AND binding_id IS NOT NULL AND source_version IS NOT NULL
                 AND kproof_version IS NOT NULL AND ((claim_id IS NOT NULL AND direct_submission_id IS NULL)
                      OR (activity_id IS NOT NULL AND direct_submission_id IS NOT NULL AND direct_submission_id ~ '^[0-9a-f]{40}$'
                          AND contributor_uid IS NOT NULL AND contributor_handle IS NOT NULL)))));
    END IF;
END $$;
ALTER TABLE goldbach_ci_receipts ADD COLUMN IF NOT EXISTS web_id text REFERENCES goldbach_web_intakes(submission_id);
ALTER TABLE goldbach_ci_receipts ADD COLUMN IF NOT EXISTS publication jsonb;
ALTER TABLE goldbach_ci_receipts ADD COLUMN IF NOT EXISTS settlement jsonb;
DO $$ BEGIN
    IF EXISTS (SELECT 1 FROM pg_constraint WHERE conrelid='goldbach_ci_receipts'::regclass
               AND conname='ci_receipt_registered_submission' AND pg_get_constraintdef(oid) NOT LIKE '%web_id%') THEN
        ALTER TABLE goldbach_ci_receipts DROP CONSTRAINT ci_receipt_registered_submission;
        ALTER TABLE goldbach_ci_receipts ADD CONSTRAINT ci_receipt_registered_submission CHECK (
            num_nonnulls(legacy_id,direct_id,web_id)=1 AND submission_id=coalesce(legacy_id,direct_id,web_id));
    END IF;
END $$;
CREATE INDEX IF NOT EXISTS ci_receipts_web_run ON goldbach_ci_receipts(web_id,run_id DESC,run_attempt DESC)
    WHERE web_id IS NOT NULL;
ALTER TABLE lean_review_assignments ADD COLUMN IF NOT EXISTS reviewer_github_uid bigint;
CREATE UNIQUE INDEX IF NOT EXISTS web_review_member_vote ON lean_review_assignments(job_id,reviewer_github_uid)
    WHERE reviewer_github_uid IS NOT NULL AND receipt->>'verdict' IN ('passed','failed');

CREATE TABLE IF NOT EXISTS lean_review_audits (
    id text PRIMARY KEY CHECK(id ~ '^[0-9a-f]{40}$'),
    job_id uuid NOT NULL UNIQUE REFERENCES lean_review_jobs(id),
    requested_by uuid REFERENCES participants(id),
    descriptor jsonb NOT NULL,
    created_at timestamptz NOT NULL DEFAULT now(),
    lease_digest bytea,
    lease_until timestamptz,
    result jsonb,
    finished_at timestamptz
);
CREATE INDEX IF NOT EXISTS lean_review_audits_pending ON lean_review_audits(created_at) WHERE result IS NULL;
ALTER TABLE lean_review_credit_settlements ADD COLUMN IF NOT EXISTS audit_id text REFERENCES lean_review_audits(id);
ALTER TABLE lean_review_credit_settlements ALTER COLUMN run_id DROP NOT NULL;
ALTER TABLE lean_review_credit_settlements ALTER COLUMN run_attempt DROP NOT NULL;
DO $$ BEGIN
    ALTER TABLE lean_review_credit_settlements ADD CONSTRAINT lean_review_credit_single_authority CHECK (
        (audit_id IS NOT NULL AND run_id IS NULL AND run_attempt IS NULL) OR
        (audit_id IS NULL AND run_id IS NOT NULL AND run_attempt IS NOT NULL));
EXCEPTION WHEN duplicate_object THEN NULL;
END $$;

CREATE TABLE IF NOT EXISTS lean_review_quality_policy (
    singleton boolean PRIMARY KEY DEFAULT true CHECK(singleton),
    calibration_percent integer CHECK(calibration_percent BETWEEN 1 AND 100),
    pause_after integer CHECK(pause_after>0),
    retire_after integer CHECK(retire_after>0),
    CHECK(retire_after IS NULL OR pause_after IS NULL OR retire_after>=pause_after)
);
INSERT INTO lean_review_quality_policy(singleton) VALUES(true) ON CONFLICT DO NOTHING;
CREATE TABLE IF NOT EXISTS lean_review_control_cases (
    job_id uuid PRIMARY KEY REFERENCES lean_review_jobs(id),
    enabled boolean NOT NULL,
    expected jsonb NOT NULL,
    registered_by uuid NOT NULL REFERENCES participants(id)
);
CREATE TABLE IF NOT EXISTS lean_review_worker_quality (
    owner uuid PRIMARY KEY REFERENCES lean_review_workers(owner),
    state text NOT NULL DEFAULT 'active' CHECK(state IN ('active','paused','requalifying','retired')),
    changed_at timestamptz NOT NULL DEFAULT now(),
    last_requalified_at timestamptz,
    recovery_id uuid,
    requested_by uuid REFERENCES participants(id)
);
ALTER TABLE lean_review_assignments ADD COLUMN IF NOT EXISTS control_expected text
    CHECK(control_expected IN ('passed','failed'));
ALTER TABLE lean_review_assignments ADD COLUMN IF NOT EXISTS control_recovery_id uuid;
CREATE TABLE IF NOT EXISTS lean_review_quality_events (
    assignment_id uuid PRIMARY KEY REFERENCES lean_review_assignments(id),
    reviewer uuid NOT NULL REFERENCES lean_review_workers(owner),
    expected text NOT NULL CHECK(expected IN ('passed','failed')),
    correct boolean NOT NULL,
    audit_id text REFERENCES lean_review_audits(id),
    created_at timestamptz NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS lean_review_quality_events_reviewer ON lean_review_quality_events(reviewer,created_at);
ALTER TABLE ci_attestations ADD COLUMN IF NOT EXISTS attested_at timestamptz NOT NULL DEFAULT now();

-- A rejected submission can be superseded by another attempt under the same AW.
ALTER TABLE ai4s_task_work ADD COLUMN IF NOT EXISTS supersedes uuid UNIQUE REFERENCES ai4s_task_work(id);
DROP INDEX IF EXISTS ai4s_task_work_number;
CREATE UNIQUE INDEX IF NOT EXISTS ai4s_current_work_number ON ai4s_task_work(work_no)
    WHERE work_no IS NOT NULL AND ended_at IS NULL;
ALTER TABLE goldbach_member_scores ADD COLUMN IF NOT EXISTS cuts bigint CHECK (cuts>=0);
