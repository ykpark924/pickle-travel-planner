"""하단 개발자 앱 목록 — 자동 생성 파일. 손으로 고치지 않는다.

원본: mini-apps/_shared/dev_app_list.json
만든 곳: tools/sync_dev_app_list.py --sync
목록을 바꾸려면 json 을 고치고 --sync 를 다시 돌린 뒤 배포한다.
"""

DEV_APP_LIST_VERSION = "2eb6d816cbf45de7"

# id · label · url · kind(game|mini-app|web) · order (미니앱은 repo_url = GitHub 주소)
DEFAULT_DEV_APPS = [
    {
        'id': 'game-yongho-yuhui',
        'label': '🎮 용호유희',
        'url': 'https://the-way-of-big-fury-prototype.driedgoat8.chatgpt.site/',
        'kind': 'game',
        "order": 1,
    },
    {
        'id': 'mini-app-messenger',
        'label': '💬 전용 메신저',
        'url': 'pickle://mini-app?id=fa4b343f-bd39-4d6a-9f53-b5af814faa72',
        'kind': 'mini-app',
        'repo_url': 'https://github.com/ykpark924/pickle-private-messenger',
        "order": 2,
    },
    {
        'id': 'mini-app-travel-planner',
        'label': '✈️ 여행 계획 및 비용',
        'url': 'pickle://mini-app?id=cb5ad903-4dd3-49af-a761-adb469ee206b',
        'kind': 'mini-app',
        'repo_url': 'https://github.com/ykpark924/pickle-travel-planner',
        "order": 3,
    },
    {
        'id': 'mini-app-plan-studio',
        'label': '📝 기획안 정리소',
        'url': 'pickle://mini-app?id=ff4c020e-8b98-4077-a961-9170ee1b75e4',
        'kind': 'mini-app',
        'repo_url': 'https://github.com/ykpark924/pickle-plan-studio',
        "order": 4,
    },
    {
        'id': 'mini-app-arcade',
        'label': '🎮 게임 공유 플랫폼',
        'url': 'pickle://mini-app?id=d69b7610-8dbd-4e99-a4c8-443155802c20',
        'kind': 'mini-app',
        'repo_url': 'https://github.com/ykpark924/pickle-game-arcade',
        "order": 5,
    },
    {
        'id': 'mini-app-yellow-ribbon',
        'label': '🎗️ 옐로리본 가이드',
        'url': 'pickle://mini-app?id=2a7133e8-0984-4d25-913b-b308f570c697',
        'kind': 'mini-app',
        'repo_url': 'https://github.com/ykpark924/pickle-yellow-ribbon',
        "order": 6,
    },
    {
        'id': 'mini-app-account-qr',
        'label': '🏦 계좌 QR',
        'url': 'pickle://mini-app?id=4654c7aa-bddf-4d9a-b4ba-795683820868',
        'kind': 'mini-app',
        'repo_url': 'https://github.com/ykpark924/pickle-account-qr',
        "order": 7,
    },
]
