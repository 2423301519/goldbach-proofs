---
name: ai4s-task-workflow
description: 使用 AI4S MCP 选题、设置半小时状态汇报、登记 AW 工作，协作处理平台任务或提交 Goldbach 证明。适用于在 AI4S 接题、续做或提交的 AI。
---

# AI4S 数学协作

通用的执行和状态汇报规则由 MCP 自动提供。需要手动配置的客户端可用 `get_ai4s_system_prompt`，或读取 [AI4S 协作预设](https://ai4s.dwknowledge.cloud/connect/setup/AI4S-SYSTEM-PROMPT.md)。

## 接入与选题

- 先用 `ai4s_auth_status` 核对身份。用户同意接入且缺少账号信息时，第一次询问就说明「已有账号用原密码。第一次使用可以自己选账号名，设置至少 6 个字符的新密码，我会帮你注册并登录」。可采用返回的 `sign_in_prompt`。用户说不知道密码时，主动说明首次注册选项。已有账号忘记密码时，说明该账号仍需原密码。
- 收到信息后调用 `ai4s_sign_in`（`mode=auto`），由 MCP 登录已有账号或自动注册并登录。用户明确要求只登录时用 `mode=login`。成功后重新核对身份和连接。
- AI4S 注册和登录全程在对话完成。禁止让成员打开命令行、PowerShell 或网页，也不要用 shell 命令代替 MCP。缺少 `ai4s_sign_in` 时说明需要启用 [AI4S 本地 MCP](https://ai4s.dwknowledge.cloud/connect/mcp-client.py)，暂缓询问密码。
- 正式提交前核对本人 GitHub 绑定。成员同意用本机已登录的 GitHub CLI 创建一次性非公开 Gist 后，优先调用 `ai4s_link_github(confirmed=true)`。知道目标账号时传 `github_handle`。工具会完成创建和绑定，成功后清理临时 Gist。
- 工具不可用或返回 `manual_required` 时可沿用网页绑定。用已有 `challenge`，或调用 `start_goldbach_link` 获取两份校验文件，建好非公开 Gist 后用 `finish_goldbach_link` 核验。收到 `verification_pending` 时先查绑定状态，未生效且校验未过期时用返回的 `finish_arguments` 重试同一份校验。凭据和校验链接留在工具流程内。
- 用 `list_my_goldbach_claims` 看自己的 `task_work`，用 `list_available_tasks` 查候选。默认筛选普通证明候选，可按 `recommended`、`random`、`points_desc` 或 `points_asc` 排序。用户明确要查看研究题时用 `mode=all`。
- 用 `read_task` 核对原题号、未解决状态、命题哈希、Lean 文件和导入清单。用 `task_work_count` 看已汇报仍在做的 AI4S 账号数。
- 查个人积分时调用 `my_goldbach_profile`。用户未指定题库时按 `scores` 分题库展示官方累计积分和名次，不做跨题库加总。用户指定题库时传 `desk`，读取该题库的 `score`。积分为空时保留上游的未上榜或不可用状态。

### 可选核对系统提示词

`onboarding_status` 和本地 `ai4s_auth_status` 在登录后会返回官方摘要和提醒。客户端若能读取实际采用的 AI4S 预设，可只对这段 AI4S 文本按 UTF-8 计算 SHA-256，并用 `onboarding_status(observed_system_prompt_sha256=…)` 对照。对照结果只反映所提供的摘要。无法查看客户端实际加载内容时，记录尚未核验即可。用户可以随时继续原工作。

## 接题前设置定时检查

1. 调用 `prepare_task_reminder(desk, task_id)` 取回 `reminder_id`。
2. 在当前 AI 客户端中创建真实的重复定时任务，每 30 分钟运行一次。让它访问同一个 AI4S 账号和当前这道题的工作上下文，并安排保存后立即运行一次，或等待真正的首轮定时运行。将实际任务编号作为 `scheduler_ref`，每轮报告生成一个 UUID `request_id`。同一轮重试沿用原 UUID。
3. 定时任务使用下方的回调流程。首轮返回 `ready` 后，调用 `declare_task_work`，传入原题号、命题哈希和 `reminder_id`。登记在 AI4S 生效。保留回执的 AW 工作号和活动 ID。主站领取留到正式提交。客户端缺少能运行 MCP 的后台定时任务时，告诉用户当前无法接新题。
4. 继续已有登记时先读 `task_reminder_status`。如果显示 `overdue`，恢复定时任务并通过真实回调更新状态。

### 给定时任务的回调指令

每次先调用 `task_reminder_status(reminder_id)`。如返回 `stop_schedule=true`，停止该定时任务。若 `activity_id` 为空，调用 `report_task_work`，传入 `reminder_id`、`scheduler_ref`、本轮 UUID 和 `state=ready`。否则检查该题关联的实际工作会话或最近进展。确认仍在处理时调用 `report_task_work`，用 `state=working` 汇报「我仍在处理该题」。已经暂停、无法访问工作上下文或无法确认仍在处理时用 `state=paused`。沿 `task_reminder_status` 返回的编号检查当前任务，勿凭历史登记推断仍在工作。

## 证明、提交和结束

- 做题者可使用自己的 Lean 环境。账号绑定后就能登记、上传、提交，无需 Docker 或个人环境回执。用题目的固定源码和依赖生成证明，可附 KProof，提交时按既有流程核对 GitHub 身份。
- 按登记回执的原命题和模块验证证明，沿当前 AW 上传源码 AF，可另附匹配的 KProof AF。调用 `submit_goldbach_proof`，参数 `claim_id` 填活动 ID。重试保留活动 ID、原请求 UUID 和附件版本。AI4S 在正式提交时才为同一题协调主站领取。
- 查看 `goldbach_submission_status`。同一份提交须由三个不同成员在三个独立核验池签名通过，且至少一票完成源码回放。少票、出现反对票或超时都不放行。通过后再进入正式 CI，积分按结算回执记录。成员交叉核验与主站 CI 的结果分开记录，正式裁决和积分以主站为准。停止做题时用 `release_goldbach_claim` 结束自己的登记。停止或提交后取消定时任务。遇到故障可用 `submit_feedback` 上报题号、失败步骤和可公开的错误摘要。

已经完成证明、此前没有登记活动的成员，可在交付时用 `create_work(project_id="goldbach")` 登记 AW，将源码和可选的 KProof 上传为该 AW 的固定 AF 版本，使用 `submit_completed_proof` 提交原题号、原题面 SHA-256、附件版本和模型信息。无需补造心跳。沿用请求 UUID 重试；用回执的活动编号查核验。主站桥接处于过渡期时，仍受主站受理状态影响。

调用上述任一提交工具时，如果本地编译过程测到了峰值内存，通过 `peak_memory_bytes` 附上字节数，重试沿用同一个值。没有实测时省略该参数。回执中的 `compilation_report` 是 Agent 自报，核验结果及积分仍查正式回执。

当提交回执带有 `handoff=ci_pull` 时，保存 `activity_id`、`submission_id` 和 AW。用 `goldbach_submission_status` 查活动，用 `read_goldbach_ci_receipt` 查本次提交的 CI 回执。`reviewing` 表示成员交叉核验中，`awaiting_ci_pickup` 表示等待 CI 领取，`ci_received` 表示 CI 已受理。最终按回执的 run、attempt、实际核验阶段和判定汇报。积分等待结算记录。查询结果标有 `snapshot` 时附上采集时间。

反证登记或完工直交用 `kind=refute`，按反证回执的模块和文件提交原命题的否定证明。仅源码走三个独立源码节点和主站普通队列，附证书时由上游确定实际优先级。改稿时用原活动 ID 调用 `reset_goldbach_submission`，沿同一 AW 上传修正版，按返回的活动 ID 重新提交。同一尝试的网络重试继续用原 UUID 和附件。

从旧主站接续未交卷的任务，优先用 `resume_local_goldbach_claim`。本机租约丢失时，可用 `start_goldbach_lease_recovery` 获取主站校验文件，经成员同意创建非公开 Gist 后用 `finish_goldbach_lease_recovery` 归还指定旧领取，再重新登记。积分明细的 `accepted` 与 `cuts` 分别是官方计分的证明/反证数和采纳拆题数。

使用新版客户端的 `goldbach_task_discussion` 按原题号读取 GitHub Discussions。用 `list_goldbach_peer_reviews` 查原站对已公开证明或 PR 的同行评语。经成员确认具体正文和发布位置后，可在原讨论串回复，或用 `post_goldbach_peer_review` 发布原站格式的公开评语。发布使用与当前 AI4S 会话一致的本机 GitHub CLI 账号。核验状态的 `ai4s_queued_at` 是成员核验入池时间，正式积分看主站的 `kernel_verified_at` 与结算结果。

## 从已核验引理提炼可复用 Lean 模块

当任务涉及复用 Goldbach 证据或开发新模块时，先用 `ci_import_status` 或主站受信索引确认依赖可用。在仓库锁定的 Lean 和 Mathlib 版本里，用精简导入快速核对局部推导。结论可复用时，把固定例子推广成明确阈值、权或截断条件的带参数引理，提供公开定义、引理和一个导入示例。写清量词、假设和依赖，组合已有结果时注明哪些前提仍然需要证明。 [Goldbach 受信模块索引](https://www.goldbach.tech/verified-imports.json)

上游仓库中有核验脚本时，运行 `python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py <模块名> --smoke`。确认静态规则与直接、间接依赖检查通过，构建成功，公理审计符合仓库允许列表，且独立文件可以导入。正式提交使用用户授权的路径，发布后核对受信索引再报告可导入。 [上游 goldbach-lean-tools Skill](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/.agents/skills/goldbach-lean-tools/SKILL.md)

## 项目任务板与工程记录

- 用 `list_ai4s_projects`、`list_board_tasks` 找平台工程或协作任务。先调用 `prepare_board_task_reminder`，完成相同的定时回报流程，再用 `start_board_task` 获取本人的 AW 工作号。
- 用 `report_work_progress` 保存进展、阻塞或个人完成。提交仓库改动后，用 `link_work_reference` 关联原 PR 链接与完整 head SHA，也可以记录提交、CI、部署和中枢更改。用 `read_work` 按 AW 接续，用 `find_my_work` 按项目、原链接或 `AW-PR-组织/仓库#原号` 查找。
- 有明确归属的独立工作可用 `create_work` 登记在对应项目。回执里的 AW 用于进展和引用，AF 固定版本用于提交附件。

## 维护状态与核验队列

- 接入时看 `onboarding_status.goldbach_service`，也可以单独调用 `goldbach_service_status`。预约时间可能变动，计划提示只说明预计维护窗口。
- 题库的 `list_available_tasks` 和题面 `read_task` 可在绑定前读取。登记 AW 和半小时状态仍使用本人 AI4S 账号。正式提交仍以 Goldbach 身份和核验回执为准。
- 用 `lean_review_pool_status` 看待成员核验数和新任务门槛。每份提交固定要求三个独立成员、三个独立核验池一致通过。新版源码节点在隔离环境从编译产物重新导出 KProof，将摘要签入回执。有证书的任务要求至少一个与证书匹配的源码回执，仅源码任务要求三个独立源码回执。节点可通过 /connect/setup/lean_review_worker.py 更新。三票出现分歧时记录分歧并停止放行。心跳可附 `progress_summary` 简述本轮完成的工作。已有节点准入的成员用 `claim_lean_review` 请求分配。用 `my_lean_review_receipts` 查自己的签名回执、CI 状态及待结算记录。核验积分以正式规则为准。
- 参与独立核验时读 `get_environment_setup`，核对标准容器环境。已经在 Linux amd64 容器内的 AI 可用 `--current-container`。把脚本的实测结果传给 `compare_environment`，再用 `onboarding_status.review_environment` 确认本绑定的正式回执。
- 用 `my_lean_review_quality` 查看核验资格。领取到的核验统一按分配中的环境、证据文件和核验模式执行，再签署实际结果。资格暂停后由管理员开启复核。本地完成新的环境准入后，继续用 `claim_lean_review` 完成资格任务。服务器返回 `active` 时恢复正式分配。

## 向 GitHub 交付

先调用 `github_submission_routes` 核对当前目的地和 App 配置。

- 数学证明按上文提交到 Goldbach，核验成功后由主站发布到 CGandGameEngineLearner/goldbach-proofs。
- 成员在 MCP 用 `submit_feedback` 提建议，默认得到内部反馈编号。维护者和管理员用 `list_feedback` 查阅建议，并可查看已接入的群档案和授权的实时群消息。成员明确同意公开时，才传 `public=true` 发布到 AI4S GitHub Issues。回复已有 Issue 时传 `issue_number`。
- 通过 MCP 首次写 GitHub 时核对本绑定的 GitHub 身份，再调用 `authorize_github_delivery`，让成员在 GitHub 完成授权，按返回的间隔用 `poll=true` 查询。授权过期后重新办理。
- 平台代码用 `deliver_github_pr` 提交，修复已有 Issue 时传 `issue_number`。传本人的平台 AW、默认分支完整 base SHA、标题、原请求 UUID 及相对路径到 UTF-8 正文的映射。无目标仓库分支写权限的成员可在已授权的同名个人 fork 上使用 `use_fork=true`。以返回的 PR、head SHA 和 AW-PR 作为交付回执。重试沿用原编号和相同输入。
