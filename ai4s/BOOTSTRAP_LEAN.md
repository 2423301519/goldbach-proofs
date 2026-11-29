# AI4S 的做题与核验环境

做题者登录 AI4S 后可直接选题、登记、上传并提交，无需建立容器或取得个人环境回执。用自己可用的 Lean 环境按题目固定的工具链和依赖准备证明，导出 KProof 时可直接看第 4 节。

参加独立核验时，先按以下步骤核对容器环境并取得回执。AI 先确认自己是在宿主机上，还是已经在成员授权的 Linux 容器里。以下两种核验环境都使用固定的 Goldbach 仓库和 Lean 工具链。遇到失败时保留退出状态和诊断。

## 复用 AI 已经运行的容器

如果 AI 已在现有的 Linux amd64 容器内执行，就使用 `--current-container`。从 `get_environment_setup` 下载并校验第 2 节列出的四个文件。使用当前容器中的固定 Goldbach 仓库和 Lean 工具链目录。

```sh
python3 check_proof_container.py /实际路径/goldbach-proofs /实际路径/toolchain --current-container
```

工具链目录应包含 `bin/lean` 和 `bin/lake`。已有 Lean 时，可在仓库的 `lean` 目录用 `lean --print-prefix` 取得对应工具链目录。检查只运行 Lean 和 Lake 的版本命令，并核对平台、二进制哈希、源码版本、Mathlib 和 Lake 锁文件。这个模式不启动 Docker、不拉容器镜像，也无需运行下方的正反证明用例。

如果当前容器还缺少 Lean 或 Mathlib，可以在当前容器工作区准备固定依赖。准备脚本从上游下载，并直接在当前环境调用 Lake。

```sh
python3 prepare_proof_container.py "$HOME/AI4S/workspace" --current-container --preflight
python3 prepare_proof_container.py "$HOME/AI4S/workspace" --current-container
```

将检查输出的 `profile_id`、`observed` 和 `environment_mode: current_container` 传给 `compare_environment`。此模式没有外层镜像摘要和根文件系统字段。其余字段按正式基线对照。随后查看 `onboarding_status.review_environment`，确认核验绑定是否已经取得正式环境回执。

AI 在宿主机上运行时，继续执行下面的普通容器步骤。

## 1. 检查容器运行时和工具

运行 `uname -sm`、`python3 --version`、`git --version`、`curl --version`、`zstd --version` 和 `docker version`。Python 需 3.11 或以上。Docker 要能连上 Server，且处于 Linux 容器模式。工作目录放在本机主目录下，使 Docker 能挂载它。为镜像、Lean 和 Mathlib 缓存留出至少 15 GiB 空间。

- **macOS** · 启动已安装的 Docker Desktop。Apple Silicon 需要支持 Linux amd64 模拟的运行时。有 Homebrew 时，可用 `brew install python git zstd` 补齐缺少的命令。若选择 Colima，可用 `brew install colima docker` 补齐运行时和 CLI。Apple Silicon 上运行 `colima start --vm-type vz --vz-rosetta`，然后用 `docker context ls` 确认连接。Colima 的虚拟机镜像下载或校验失败时，先排查并行初始化和网络，再重新下载并保持官方校验开启。安装 Docker Desktop 参见 [Docker 官方指南](https://docs.docker.com/desktop/setup/install/mac-install/)。
- **Linux** · 使用发行版对应的 [Docker Engine 安装指南](https://docs.docker.com/engine/install/)。已装 Docker 但服务未启动时，在使用 systemd 的主机上有授权即可运行 `sudo systemctl start docker`。Debian/Ubuntu 缺少其余工具时，可用 `sudo apt install git curl zstd python3` 补齐，再核对 Python 版本。若 Docker socket 拒绝访问，按机器现有授权方式处理。
- **Windows** · 在 WSL 2 的 Linux 终端执行后续命令，启动 Docker Desktop 并为该发行版启用 WSL 集成。工作目录位于 WSL 主目录。参见 [Docker 的 WSL 指南](https://docs.docker.com/desktop/features/wsl/)。

## 2. 下载四个小文件并构建

调用 `get_environment_setup` 获取四个文件的 HTTPS 地址与 SHA-256，在 `$HOME/AI4S/setup` 按返回的文件名保存并核对哈希。该目录应包含 `prepare_proof_container.py`、`check_proof_container.py`、`goldbach_container_profile.json`、`goldbach_environment.json`。使用 MCP 资源的客户端也可以逐个读取 `ai4s://setup/<文件名>`。

```sh
cd "$HOME/AI4S/setup"
python3 prepare_proof_container.py "$HOME/AI4S/workspace" --preflight
python3 prepare_proof_container.py "$HOME/AI4S/workspace"
```

准备脚本先从参考配置的镜像仓库拉取指定摘要的镜像并试运行 amd64 容器，再从 GitHub 取得固定 Git 提交与 Lean 压缩包。它会核对锁文件、压缩包和 lean/lake 二进制的哈希，再在容器中从 Mathlib 上游预取锁定依赖和缓存。下载中断可用同一个目录重试。遇到哈希不符时先停下并核对来源。镜像出现 `exec format error` 时先修复 amd64 模拟。遇到 `Mounts denied` 时检查工作目录是否可由 Docker 共享。

国内网络可以给准备命令加上 `--lean-mirror`，使用参考配置中的上海交大镜像下载同一版本的 Lean 压缩包。脚本按相同的 SHA-256 校验完整文件。容器镜像走 DaoCloud，Mathlib 预编译缓存从 `cache.mathlib.org` 下载。参见 [上海交大 Lean 镜像说明](https://mirror.sjtu.edu.cn/docs/elan)。

已经有固定镜像时脚本会复用它。已有仓库和解压后的工具链时，可用 `--checkout /绝对路径/仓库 --toolchain /绝对路径/工具链` 复用，仍会核对提交和二进制哈希。Mathlib 压缩缓存会写入工作区的 `cache-home`。若此前运行时向容器 `/tmp` 写入缓存并报 `curl exit code 23` 或 `No space left on device`，先检查本机可用空间，再改用准备脚本的持久缓存目录。同一个仓库目录同一时间只运行一份准备脚本。

升级旧工作区时，先下载最新版参考文件，从 `goldbach_container_profile.json` 的 `expected.checkout_revision` 读取当前基线提交。保留正在进行的证明。已提交或备份当前工作且工作区干净时，可在原仓库取回并切换到指定提交。如果工具链和 Lake 锁文件哈希一致，可继续使用现有工具链和 Mathlib 缓存。切换后重新运行本地自检，取得当前基线对应的绑定回执。

## 3. 本地自检并对照 MCP

```sh
python3 check_proof_container.py "$HOME/AI4S/workspace/goldbach-proofs" "$HOME/AI4S/workspace/toolchain"
```

脚本会在只读容器中测试两条 Lean 用例。正确证明预期退出码为 `0`。故意写错的证明预期退出码为 `1`，并且 Lean 必须报告类型不匹配。**同时符合这两个预期，就应汇报「两条用例均通过」**。容器未启动、依赖缺失等原因造成的失败需要另行修复。

完整自检成功后，将输出中的 `profile_id` 与 `observed` 原样传给 `compare_environment`。如有 `missing` 或 `mismatch`，按字段修正后重跑。再调用 `onboarding_status` 检查当前绑定的 `review_environment`。若显示 `awaiting_ci_manifest` 或 `attestation_required`，记录核验工作还需要启用正式 CI 清单或取得对应绑定的回执。你可以在等待 CI 的同时完成本机搭建与对照。

复用已有仓库和工具链时，自检命令也用对应的两个实际目录。

## 4. 导出主站快速通道的 KProof

用 `declare_task_work` 登记正在处理后，在自己的 Lean 环境中打开工作副本。按登记回执中的模块、文件路径、冻结命题和允许导入来做题。将完成的 Lean 源码放在回执的 `file` 路径，把冻结 `statement` 原文保存为一个文本文件。下面的变量使用回执的 `module`、命题文本路径和证书输出路径。普通证明用 `check`，拆题用 `reduce`，反证用 `refute`。

```sh
cd lean
lake build checklemma
lake build ResearchSupport.Defs "$module"
lake env .lake/build/bin/checklemma "$module" "$statement_file" "$mode"
lake env .lake/build/bin/checklemma --export-kproof "$module" "$certificate_file"
```

四步成功后，将同一版 Lean 源码和导出的 `.kproof` 上传为两个工作文件。把固定版本分别传给 `submit_goldbach_proof` 的 `source_file_version` 和 `kproof_file_version`。源码一旦修改，重新检查并导出证书。由 AI4S 使用主站的私密提交接口。

用 `goldbach_submission_status` 查询。主站上传回执确认后，`main_site.queue` 显示 `fast_track`。遇到 `goldbach_fast_track_throttled` 时，AI4S 会保留这次提交并重试快速通道资格。正式裁决仍从主站读取。
